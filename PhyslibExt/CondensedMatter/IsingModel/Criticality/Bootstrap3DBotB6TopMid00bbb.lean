/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd24
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd25
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd26
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd27
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd28
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd29
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbOdd30

/-!
# Mixed Odd (Final) for `[0.517131,0.517175]x[1.399063,1.399125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [50..58]` for `b6tm_00bbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00bbb_od50_0 :
    b6tm_00bbb_odBoxOk 50
      ⟨204, 205, 4, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_1 :
    b6tm_00bbb_odBoxOk 50
      ⟨205, 206, 4, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_2 :
    b6tm_00bbb_odBoxOk 50
      ⟨206, 207, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_3 :
    b6tm_00bbb_odBoxOk 50
      ⟨207, 208, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_4 :
    b6tm_00bbb_odBoxOk 50
      ⟨208, 209, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_5 :
    b6tm_00bbb_odBoxOk 50
      ⟨209, 210, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_6 :
    b6tm_00bbb_odBoxOk 50
      ⟨210, 211, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_7 :
    b6tm_00bbb_odBoxOk 50
      ⟨211, 212, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_8 :
    b6tm_00bbb_odBoxOk 50
      ⟨106, 107, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_9 :
    b6tm_00bbb_odBoxOk 50
      ⟨107, 108, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_10 :
    b6tm_00bbb_odBoxOk 50
      ⟨108, 109, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_11 :
    b6tm_00bbb_odBoxOk 50
      ⟨109, 110, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_12 :
    b6tm_00bbb_odBoxOk 50
      ⟨110, 111, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_13 :
    b6tm_00bbb_odBoxOk 50
      ⟨111, 112, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_14 :
    b6tm_00bbb_odBoxOk 50
      ⟨112, 113, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_15 :
    b6tm_00bbb_odBoxOk 50
      ⟨113, 114, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_16 :
    b6tm_00bbb_odBoxOk 50
      ⟨114, 115, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_17 :
    b6tm_00bbb_odBoxOk 50
      ⟨115, 116, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_18 :
    b6tm_00bbb_odBoxOk 50
      ⟨116, 117, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_19 :
    b6tm_00bbb_odBoxOk 50
      ⟨117, 118, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_20 :
    b6tm_00bbb_odBoxOk 50
      ⟨118, 119, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_21 :
    b6tm_00bbb_odBoxOk 50
      ⟨119, 120, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od50_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 50
      60 1 51 1 b6tm_00bbb_od50_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od50_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od51_0 :
    b6tm_00bbb_odBoxOk 51
      ⟨104, 105, 2, 8, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_1 :
    b6tm_00bbb_odBoxOk 51
      ⟨210, 211, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_2 :
    b6tm_00bbb_odBoxOk 51
      ⟨211, 213, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_3 :
    b6tm_00bbb_odBoxOk 51
      ⟨213, 215, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_4 :
    b6tm_00bbb_odBoxOk 51
      ⟨215, 217, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_5 :
    b6tm_00bbb_odBoxOk 51
      ⟨217, 219, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_6 :
    b6tm_00bbb_odBoxOk 51
      ⟨219, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_7 :
    b6tm_00bbb_odBoxOk 51
      ⟨221, 223, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_8 :
    b6tm_00bbb_odBoxOk 51
      ⟨223, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_9 :
    b6tm_00bbb_odBoxOk 51
      ⟨225, 227, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_10 :
    b6tm_00bbb_odBoxOk 51
      ⟨227, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_11 :
    b6tm_00bbb_odBoxOk 51
      ⟨229, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_12 :
    b6tm_00bbb_odBoxOk 51
      ⟨231, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_13 :
    b6tm_00bbb_odBoxOk 51
      ⟨233, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_14 :
    b6tm_00bbb_odBoxOk 51
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_15 :
    b6tm_00bbb_odBoxOk 51
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od51_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 51
      60 1 52 1 b6tm_00bbb_od51_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od51_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od52_0 :
    b6tm_00bbb_odBoxOk 52
      ⟨212, 213, 4, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_1 :
    b6tm_00bbb_odBoxOk 52
      ⟨213, 214, 4, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_2 :
    b6tm_00bbb_odBoxOk 52
      ⟨214, 215, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_3 :
    b6tm_00bbb_odBoxOk 52
      ⟨215, 216, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_4 :
    b6tm_00bbb_odBoxOk 52
      ⟨216, 217, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_5 :
    b6tm_00bbb_odBoxOk 52
      ⟨217, 218, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_6 :
    b6tm_00bbb_odBoxOk 52
      ⟨218, 219, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_7 :
    b6tm_00bbb_odBoxOk 52
      ⟨219, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_8 :
    b6tm_00bbb_odBoxOk 52
      ⟨221, 223, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_9 :
    b6tm_00bbb_odBoxOk 52
      ⟨223, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_10 :
    b6tm_00bbb_odBoxOk 52
      ⟨225, 227, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_11 :
    b6tm_00bbb_odBoxOk 52
      ⟨227, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_12 :
    b6tm_00bbb_odBoxOk 52
      ⟨229, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_13 :
    b6tm_00bbb_odBoxOk 52
      ⟨231, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_14 :
    b6tm_00bbb_odBoxOk 52
      ⟨233, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_15 :
    b6tm_00bbb_odBoxOk 52
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_16 :
    b6tm_00bbb_odBoxOk 52
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od52_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 52
      60 1 53 1 b6tm_00bbb_od52_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od52_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od53_0 :
    b6tm_00bbb_odBoxOk 53
      ⟨108, 109, 2, 6, 6, 3, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_1 :
    b6tm_00bbb_odBoxOk 53
      ⟨218, 219, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_2 :
    b6tm_00bbb_odBoxOk 53
      ⟨219, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_3 :
    b6tm_00bbb_odBoxOk 53
      ⟨221, 223, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_4 :
    b6tm_00bbb_odBoxOk 53
      ⟨223, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_5 :
    b6tm_00bbb_odBoxOk 53
      ⟨225, 227, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_6 :
    b6tm_00bbb_odBoxOk 53
      ⟨227, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_7 :
    b6tm_00bbb_odBoxOk 53
      ⟨229, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_8 :
    b6tm_00bbb_odBoxOk 53
      ⟨231, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_9 :
    b6tm_00bbb_odBoxOk 53
      ⟨233, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_10 :
    b6tm_00bbb_odBoxOk 53
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_11 :
    b6tm_00bbb_odBoxOk 53
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od53_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 53
      60 1 54 1 b6tm_00bbb_od53_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od53_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od54_0 :
    b6tm_00bbb_odBoxOk 54
      ⟨220, 221, 4, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_1 :
    b6tm_00bbb_odBoxOk 54
      ⟨221, 222, 4, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_2 :
    b6tm_00bbb_odBoxOk 54
      ⟨222, 223, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_3 :
    b6tm_00bbb_odBoxOk 54
      ⟨223, 224, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_4 :
    b6tm_00bbb_odBoxOk 54
      ⟨224, 225, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_5 :
    b6tm_00bbb_odBoxOk 54
      ⟨225, 227, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_6 :
    b6tm_00bbb_odBoxOk 54
      ⟨227, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_7 :
    b6tm_00bbb_odBoxOk 54
      ⟨229, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_8 :
    b6tm_00bbb_odBoxOk 54
      ⟨231, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_9 :
    b6tm_00bbb_odBoxOk 54
      ⟨233, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_10 :
    b6tm_00bbb_odBoxOk 54
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_11 :
    b6tm_00bbb_odBoxOk 54
      ⟨474, 477, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_12 :
    b6tm_00bbb_odBoxOk 54
      ⟨477, 480, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od54_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 54
      60 1 55 1 b6tm_00bbb_od54_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od54_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od55_0 :
    b6tm_00bbb_odBoxOk 55
      ⟨112, 113, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_1 :
    b6tm_00bbb_odBoxOk 55
      ⟨226, 227, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_2 :
    b6tm_00bbb_odBoxOk 55
      ⟨227, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_3 :
    b6tm_00bbb_odBoxOk 55
      ⟨229, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_4 :
    b6tm_00bbb_odBoxOk 55
      ⟨231, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_5 :
    b6tm_00bbb_odBoxOk 55
      ⟨233, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_6 :
    b6tm_00bbb_odBoxOk 55
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_7 :
    b6tm_00bbb_odBoxOk 55
      ⟨237, 240, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od55_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 55
      60 1 56 1 b6tm_00bbb_od55_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od55_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od56_0 :
    b6tm_00bbb_odBoxOk 56
      ⟨228, 229, 4, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_1 :
    b6tm_00bbb_odBoxOk 56
      ⟨229, 230, 4, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_2 :
    b6tm_00bbb_odBoxOk 56
      ⟨230, 231, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_3 :
    b6tm_00bbb_odBoxOk 56
      ⟨231, 232, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_4 :
    b6tm_00bbb_odBoxOk 56
      ⟨232, 233, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_5 :
    b6tm_00bbb_odBoxOk 56
      ⟨233, 235, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_6 :
    b6tm_00bbb_odBoxOk 56
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_7 :
    b6tm_00bbb_odBoxOk 56
      ⟨474, 477, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_8 :
    b6tm_00bbb_odBoxOk 56
      ⟨477, 480, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od56_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 56
      60 1 57 1 b6tm_00bbb_od56_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od56_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od57_0 :
    b6tm_00bbb_odBoxOk 57
      ⟨116, 117, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od57_1 :
    b6tm_00bbb_odBoxOk 57
      ⟨234, 235, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od57_2 :
    b6tm_00bbb_odBoxOk 57
      ⟨235, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od57_3 :
    b6tm_00bbb_odBoxOk 57
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od57_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 57
      60 1 58 1 b6tm_00bbb_od57_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od57_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od57_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od57_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od57_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_od58_0 :
    b6tm_00bbb_odBoxOk 58
      ⟨236, 237, 4, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od58_1 :
    b6tm_00bbb_odBoxOk 58
      ⟨237, 238, 4, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od58_2 :
    b6tm_00bbb_odBoxOk 58
      ⟨238, 239, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od58_3 :
    b6tm_00bbb_odBoxOk 58
      ⟨239, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od58_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 58
      60 1 59 1 b6tm_00bbb_od58_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od58_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od58_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od58_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od58_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6tm_00bbb_odd_ok :
    checkOddContinuumFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000
      60 1 b6tm_00bbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6tm_00bbb_od0_ok
  | 1 => exact b6tm_00bbb_od1_ok
  | 2 => exact b6tm_00bbb_od2_ok
  | 3 => exact b6tm_00bbb_od3_ok
  | 4 => exact b6tm_00bbb_od4_ok
  | 5 => exact b6tm_00bbb_od5_ok
  | 6 => exact b6tm_00bbb_od6_ok
  | 7 => exact b6tm_00bbb_od7_ok
  | 8 => exact b6tm_00bbb_od8_ok
  | 9 => exact b6tm_00bbb_od9_ok
  | 10 => exact b6tm_00bbb_od10_ok
  | 11 => exact b6tm_00bbb_od11_ok
  | 12 => exact b6tm_00bbb_od12_ok
  | 13 => exact b6tm_00bbb_od13_ok
  | 14 => exact b6tm_00bbb_od14_ok
  | 15 => exact b6tm_00bbb_od15_ok
  | 16 => exact b6tm_00bbb_od16_ok
  | 17 => exact b6tm_00bbb_od17_ok
  | 18 => exact b6tm_00bbb_od18_ok
  | 19 => exact b6tm_00bbb_od19_ok
  | 20 => exact b6tm_00bbb_od20_ok
  | 21 => exact b6tm_00bbb_od21_ok
  | 22 => exact b6tm_00bbb_od22_ok
  | 23 => exact b6tm_00bbb_od23_ok
  | 24 => exact b6tm_00bbb_od24_ok
  | 25 => exact b6tm_00bbb_od25_ok
  | 26 => exact b6tm_00bbb_od26_ok
  | 27 => exact b6tm_00bbb_od27_ok
  | 28 => exact b6tm_00bbb_od28_ok
  | 29 => exact b6tm_00bbb_od29_ok
  | 30 => exact b6tm_00bbb_od30_ok
  | 31 => exact b6tm_00bbb_od31_ok
  | 32 => exact b6tm_00bbb_od32_ok
  | 33 => exact b6tm_00bbb_od33_ok
  | 34 => exact b6tm_00bbb_od34_ok
  | 35 => exact b6tm_00bbb_od35_ok
  | 36 => exact b6tm_00bbb_od36_ok
  | 37 => exact b6tm_00bbb_od37_ok
  | 38 => exact b6tm_00bbb_od38_ok
  | 39 => exact b6tm_00bbb_od39_ok
  | 40 => exact b6tm_00bbb_od40_ok
  | 41 => exact b6tm_00bbb_od41_ok
  | 42 => exact b6tm_00bbb_od42_ok
  | 43 => exact b6tm_00bbb_od43_ok
  | 44 => exact b6tm_00bbb_od44_ok
  | 45 => exact b6tm_00bbb_od45_ok
  | 46 => exact b6tm_00bbb_od46_ok
  | 47 => exact b6tm_00bbb_od47_ok
  | 48 => exact b6tm_00bbb_od48_ok
  | 49 => exact b6tm_00bbb_od49_ok
  | 50 => exact b6tm_00bbb_od50_ok
  | 51 => exact b6tm_00bbb_od51_ok
  | 52 => exact b6tm_00bbb_od52_ok
  | 53 => exact b6tm_00bbb_od53_ok
  | 54 => exact b6tm_00bbb_od54_ok
  | 55 => exact b6tm_00bbb_od55_ok
  | 56 => exact b6tm_00bbb_od56_ok
  | 57 => exact b6tm_00bbb_od57_ok
  | 58 => exact b6tm_00bbb_od58_ok
  | _ + 59 => simp [b6tm_00bbb_oddSpins] at hℓ

theorem b6tm_00bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82741 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82748 : ℝ) / 160000)
    (he0 : (223850 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223860 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  b6tm_00bbb_excluded_of_parts
    b6tm_00bbb_coneE_ok b6tm_00bbb_coneP_ok b6tm_00bbb_coneN_ok
    b6tm_00bbb_even_ok
    b6tm_00bbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
