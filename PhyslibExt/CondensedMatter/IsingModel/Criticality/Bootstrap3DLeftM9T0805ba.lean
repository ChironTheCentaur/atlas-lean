/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baOdd16

/-!
# Mixed Odd (Final) for `[0.5165,0.51675]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [49..58]` for `m9t08_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05ba_od49_0 :
    m9t08_05ba_odBoxOk 49
      ⟨100, 101, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_1 :
    m9t08_05ba_odBoxOk 49
      ⟨202, 203, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_2 :
    m9t08_05ba_odBoxOk 49
      ⟨203, 205, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_3 :
    m9t08_05ba_odBoxOk 49
      ⟨205, 209, 4, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_4 :
    m9t08_05ba_odBoxOk 49
      ⟨209, 213, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_5 :
    m9t08_05ba_odBoxOk 49
      ⟨213, 217, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_6 :
    m9t08_05ba_odBoxOk 49
      ⟨217, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_7 :
    m9t08_05ba_odBoxOk 49
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_8 :
    m9t08_05ba_odBoxOk 49
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_9 :
    m9t08_05ba_odBoxOk 49
      ⟨229, 237, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_10 :
    m9t08_05ba_odBoxOk 49
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od49_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 49
      60 1 50 1 m9t08_05ba_od49_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od49_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od50_0 :
    m9t08_05ba_odBoxOk 50
      ⟨102, 103, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_1 :
    m9t08_05ba_odBoxOk 50
      ⟨103, 104, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_2 :
    m9t08_05ba_odBoxOk 50
      ⟨104, 105, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_3 :
    m9t08_05ba_odBoxOk 50
      ⟨105, 107, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_4 :
    m9t08_05ba_odBoxOk 50
      ⟨107, 109, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_5 :
    m9t08_05ba_odBoxOk 50
      ⟨109, 111, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_6 :
    m9t08_05ba_odBoxOk 50
      ⟨111, 113, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_7 :
    m9t08_05ba_odBoxOk 50
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_8 :
    m9t08_05ba_odBoxOk 50
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_9 :
    m9t08_05ba_odBoxOk 50
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od50_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 50
      60 1 51 1 m9t08_05ba_od50_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od50_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od51_0 :
    m9t08_05ba_odBoxOk 51
      ⟨104, 105, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_1 :
    m9t08_05ba_odBoxOk 51
      ⟨210, 211, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_2 :
    m9t08_05ba_odBoxOk 51
      ⟨211, 213, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_3 :
    m9t08_05ba_odBoxOk 51
      ⟨213, 217, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_4 :
    m9t08_05ba_odBoxOk 51
      ⟨217, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_5 :
    m9t08_05ba_odBoxOk 51
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_6 :
    m9t08_05ba_odBoxOk 51
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_7 :
    m9t08_05ba_odBoxOk 51
      ⟨229, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_8 :
    m9t08_05ba_odBoxOk 51
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od51_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 51
      60 1 52 1 m9t08_05ba_od51_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od51_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od52_0 :
    m9t08_05ba_odBoxOk 52
      ⟨106, 107, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_1 :
    m9t08_05ba_odBoxOk 52
      ⟨107, 108, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_2 :
    m9t08_05ba_odBoxOk 52
      ⟨108, 109, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_3 :
    m9t08_05ba_odBoxOk 52
      ⟨109, 111, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_4 :
    m9t08_05ba_odBoxOk 52
      ⟨111, 113, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_5 :
    m9t08_05ba_odBoxOk 52
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_6 :
    m9t08_05ba_odBoxOk 52
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_7 :
    m9t08_05ba_odBoxOk 52
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od52_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 52
      60 1 53 1 m9t08_05ba_od52_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od52_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od53_0 :
    m9t08_05ba_odBoxOk 53
      ⟨108, 109, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_1 :
    m9t08_05ba_odBoxOk 53
      ⟨218, 219, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_2 :
    m9t08_05ba_odBoxOk 53
      ⟨219, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_3 :
    m9t08_05ba_odBoxOk 53
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_4 :
    m9t08_05ba_odBoxOk 53
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_5 :
    m9t08_05ba_odBoxOk 53
      ⟨229, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_6 :
    m9t08_05ba_odBoxOk 53
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od53_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 53
      60 1 54 1 m9t08_05ba_od53_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od53_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od54_0 :
    m9t08_05ba_odBoxOk 54
      ⟨110, 111, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_1 :
    m9t08_05ba_odBoxOk 54
      ⟨111, 112, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_2 :
    m9t08_05ba_odBoxOk 54
      ⟨112, 113, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_3 :
    m9t08_05ba_odBoxOk 54
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_4 :
    m9t08_05ba_odBoxOk 54
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_5 :
    m9t08_05ba_odBoxOk 54
      ⟨234, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_6 :
    m9t08_05ba_odBoxOk 54
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od54_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 54
      60 1 55 1 m9t08_05ba_od54_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od54_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od55_0 :
    m9t08_05ba_odBoxOk 55
      ⟨112, 113, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od55_1 :
    m9t08_05ba_odBoxOk 55
      ⟨113, 114, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od55_2 :
    m9t08_05ba_odBoxOk 55
      ⟨114, 115, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od55_3 :
    m9t08_05ba_odBoxOk 55
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od55_4 :
    m9t08_05ba_odBoxOk 55
      ⟨117, 120, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od55_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 55
      60 1 56 1 m9t08_05ba_od55_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od55_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od55_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od55_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od55_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od55_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od56_0 :
    m9t08_05ba_odBoxOk 56
      ⟨114, 115, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od56_1 :
    m9t08_05ba_odBoxOk 56
      ⟨115, 116, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od56_2 :
    m9t08_05ba_odBoxOk 56
      ⟨116, 117, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od56_3 :
    m9t08_05ba_odBoxOk 56
      ⟨117, 119, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od56_4 :
    m9t08_05ba_odBoxOk 56
      ⟨119, 120, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od56_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 56
      60 1 57 1 m9t08_05ba_od56_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od56_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od56_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od56_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od56_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od56_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od57_0 :
    m9t08_05ba_odBoxOk 57
      ⟨116, 117, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od57_1 :
    m9t08_05ba_odBoxOk 57
      ⟨117, 118, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od57_2 :
    m9t08_05ba_odBoxOk 57
      ⟨59, 60, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od57_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 57
      60 1 58 1 m9t08_05ba_od57_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od57_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od57_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od57_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_od58_0 :
    m9t08_05ba_odBoxOk 58
      ⟨118, 119, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od58_1 :
    m9t08_05ba_odBoxOk 58
      ⟨119, 120, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od58_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 58
      60 1 59 1 m9t08_05ba_od58_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od58_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od58_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_05ba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000
      60 1 m9t08_05ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t08_05ba_od0_ok
  | 1 => exact m9t08_05ba_od1_ok
  | 2 => exact m9t08_05ba_od2_ok
  | 3 => exact m9t08_05ba_od3_ok
  | 4 => exact m9t08_05ba_od4_ok
  | 5 => exact m9t08_05ba_od5_ok
  | 6 => exact m9t08_05ba_od6_ok
  | 7 => exact m9t08_05ba_od7_ok
  | 8 => exact m9t08_05ba_od8_ok
  | 9 => exact m9t08_05ba_od9_ok
  | 10 => exact m9t08_05ba_od10_ok
  | 11 => exact m9t08_05ba_od11_ok
  | 12 => exact m9t08_05ba_od12_ok
  | 13 => exact m9t08_05ba_od13_ok
  | 14 => exact m9t08_05ba_od14_ok
  | 15 => exact m9t08_05ba_od15_ok
  | 16 => exact m9t08_05ba_od16_ok
  | 17 => exact m9t08_05ba_od17_ok
  | 18 => exact m9t08_05ba_od18_ok
  | 19 => exact m9t08_05ba_od19_ok
  | 20 => exact m9t08_05ba_od20_ok
  | 21 => exact m9t08_05ba_od21_ok
  | 22 => exact m9t08_05ba_od22_ok
  | 23 => exact m9t08_05ba_od23_ok
  | 24 => exact m9t08_05ba_od24_ok
  | 25 => exact m9t08_05ba_od25_ok
  | 26 => exact m9t08_05ba_od26_ok
  | 27 => exact m9t08_05ba_od27_ok
  | 28 => exact m9t08_05ba_od28_ok
  | 29 => exact m9t08_05ba_od29_ok
  | 30 => exact m9t08_05ba_od30_ok
  | 31 => exact m9t08_05ba_od31_ok
  | 32 => exact m9t08_05ba_od32_ok
  | 33 => exact m9t08_05ba_od33_ok
  | 34 => exact m9t08_05ba_od34_ok
  | 35 => exact m9t08_05ba_od35_ok
  | 36 => exact m9t08_05ba_od36_ok
  | 37 => exact m9t08_05ba_od37_ok
  | 38 => exact m9t08_05ba_od38_ok
  | 39 => exact m9t08_05ba_od39_ok
  | 40 => exact m9t08_05ba_od40_ok
  | 41 => exact m9t08_05ba_od41_ok
  | 42 => exact m9t08_05ba_od42_ok
  | 43 => exact m9t08_05ba_od43_ok
  | 44 => exact m9t08_05ba_od44_ok
  | 45 => exact m9t08_05ba_od45_ok
  | 46 => exact m9t08_05ba_od46_ok
  | 47 => exact m9t08_05ba_od47_ok
  | 48 => exact m9t08_05ba_od48_ok
  | 49 => exact m9t08_05ba_od49_ok
  | 50 => exact m9t08_05ba_od50_ok
  | 51 => exact m9t08_05ba_od51_ok
  | 52 => exact m9t08_05ba_od52_ok
  | 53 => exact m9t08_05ba_od53_ok
  | 54 => exact m9t08_05ba_od54_ok
  | 55 => exact m9t08_05ba_od55_ok
  | 56 => exact m9t08_05ba_od56_ok
  | 57 => exact m9t08_05ba_od57_ok
  | 58 => exact m9t08_05ba_od58_ok
  | _ + 59 => simp [m9t08_05ba_oddSpins] at hℓ

theorem m9t08_05ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2066 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2067 : ℝ) / 4000)
    (he0 : (5594 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5596 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t08_05ba_excluded_of_parts
    m9t08_05ba_coneE_ok m9t08_05ba_coneP_ok m9t08_05ba_coneN_ok
    m9t08_05ba_even_ok
    m9t08_05ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
