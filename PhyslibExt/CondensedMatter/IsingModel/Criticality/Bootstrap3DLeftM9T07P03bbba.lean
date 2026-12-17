/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaOdd12

/-!
# Mixed Odd (Final) for `[0.51675,0.516875]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..46]` for `m9t07p_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbba_od25_0 :
    m9t07p_03bbba_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_1 :
    m9t07p_03bbba_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_2 :
    m9t07p_03bbba_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_3 :
    m9t07p_03bbba_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_4 :
    m9t07p_03bbba_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_5 :
    m9t07p_03bbba_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_6 :
    m9t07p_03bbba_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_7 :
    m9t07p_03bbba_odBoxOk 25
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_8 :
    m9t07p_03bbba_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_9 :
    m9t07p_03bbba_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_10 :
    m9t07p_03bbba_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_11 :
    m9t07p_03bbba_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_12 :
    m9t07p_03bbba_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_13 :
    m9t07p_03bbba_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_14 :
    m9t07p_03bbba_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_15 :
    m9t07p_03bbba_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_16 :
    m9t07p_03bbba_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_17 :
    m9t07p_03bbba_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_18 :
    m9t07p_03bbba_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_19 :
    m9t07p_03bbba_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_20 :
    m9t07p_03bbba_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_21 :
    m9t07p_03bbba_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_22 :
    m9t07p_03bbba_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 25
      48 1 26 1 m9t07p_03bbba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od26_0 :
    m9t07p_03bbba_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_1 :
    m9t07p_03bbba_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_2 :
    m9t07p_03bbba_odBoxOk 26
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_3 :
    m9t07p_03bbba_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_4 :
    m9t07p_03bbba_odBoxOk 26
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_5 :
    m9t07p_03bbba_odBoxOk 26
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_6 :
    m9t07p_03bbba_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_7 :
    m9t07p_03bbba_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_8 :
    m9t07p_03bbba_odBoxOk 26
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_9 :
    m9t07p_03bbba_odBoxOk 26
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_10 :
    m9t07p_03bbba_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_11 :
    m9t07p_03bbba_odBoxOk 26
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_12 :
    m9t07p_03bbba_odBoxOk 26
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_13 :
    m9t07p_03bbba_odBoxOk 26
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_14 :
    m9t07p_03bbba_odBoxOk 26
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_15 :
    m9t07p_03bbba_odBoxOk 26
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_16 :
    m9t07p_03bbba_odBoxOk 26
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_17 :
    m9t07p_03bbba_odBoxOk 26
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_18 :
    m9t07p_03bbba_odBoxOk 26
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_19 :
    m9t07p_03bbba_odBoxOk 26
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_20 :
    m9t07p_03bbba_odBoxOk 26
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_21 :
    m9t07p_03bbba_odBoxOk 26
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_22 :
    m9t07p_03bbba_odBoxOk 26
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_23 :
    m9t07p_03bbba_odBoxOk 26
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 26
      48 1 27 1 m9t07p_03bbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od26_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od27_0 :
    m9t07p_03bbba_odBoxOk 27
      ⟨56, 57, 2, 20, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_1 :
    m9t07p_03bbba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_2 :
    m9t07p_03bbba_odBoxOk 27
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_3 :
    m9t07p_03bbba_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_4 :
    m9t07p_03bbba_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_5 :
    m9t07p_03bbba_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_6 :
    m9t07p_03bbba_odBoxOk 27
      ⟨123, 127, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_7 :
    m9t07p_03bbba_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_8 :
    m9t07p_03bbba_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_9 :
    m9t07p_03bbba_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_10 :
    m9t07p_03bbba_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_11 :
    m9t07p_03bbba_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_12 :
    m9t07p_03bbba_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_13 :
    m9t07p_03bbba_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_14 :
    m9t07p_03bbba_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_15 :
    m9t07p_03bbba_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_16 :
    m9t07p_03bbba_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_17 :
    m9t07p_03bbba_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_18 :
    m9t07p_03bbba_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_19 :
    m9t07p_03bbba_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_20 :
    m9t07p_03bbba_odBoxOk 27
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_21 :
    m9t07p_03bbba_odBoxOk 27
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 27
      48 1 28 1 m9t07p_03bbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od27_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od28_0 :
    m9t07p_03bbba_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_1 :
    m9t07p_03bbba_odBoxOk 28
      ⟨118, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_2 :
    m9t07p_03bbba_odBoxOk 28
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_3 :
    m9t07p_03bbba_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_4 :
    m9t07p_03bbba_odBoxOk 28
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_5 :
    m9t07p_03bbba_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_6 :
    m9t07p_03bbba_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_7 :
    m9t07p_03bbba_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_8 :
    m9t07p_03bbba_odBoxOk 28
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_9 :
    m9t07p_03bbba_odBoxOk 28
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_10 :
    m9t07p_03bbba_odBoxOk 28
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_11 :
    m9t07p_03bbba_odBoxOk 28
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_12 :
    m9t07p_03bbba_odBoxOk 28
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_13 :
    m9t07p_03bbba_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_14 :
    m9t07p_03bbba_odBoxOk 28
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_15 :
    m9t07p_03bbba_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_16 :
    m9t07p_03bbba_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_17 :
    m9t07p_03bbba_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_18 :
    m9t07p_03bbba_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_19 :
    m9t07p_03bbba_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_20 :
    m9t07p_03bbba_odBoxOk 28
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_21 :
    m9t07p_03bbba_odBoxOk 28
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_22 :
    m9t07p_03bbba_odBoxOk 28
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 28
      48 1 29 1 m9t07p_03bbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od28_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od29_0 :
    m9t07p_03bbba_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_1 :
    m9t07p_03bbba_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_2 :
    m9t07p_03bbba_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_3 :
    m9t07p_03bbba_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_4 :
    m9t07p_03bbba_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_5 :
    m9t07p_03bbba_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_6 :
    m9t07p_03bbba_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_7 :
    m9t07p_03bbba_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_8 :
    m9t07p_03bbba_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_9 :
    m9t07p_03bbba_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_10 :
    m9t07p_03bbba_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_11 :
    m9t07p_03bbba_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_12 :
    m9t07p_03bbba_odBoxOk 29
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_13 :
    m9t07p_03bbba_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_14 :
    m9t07p_03bbba_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_15 :
    m9t07p_03bbba_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_16 :
    m9t07p_03bbba_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_17 :
    m9t07p_03bbba_odBoxOk 29
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_18 :
    m9t07p_03bbba_odBoxOk 29
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_19 :
    m9t07p_03bbba_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 29
      48 1 30 1 m9t07p_03bbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od30_0 :
    m9t07p_03bbba_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_1 :
    m9t07p_03bbba_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_2 :
    m9t07p_03bbba_odBoxOk 30
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_3 :
    m9t07p_03bbba_odBoxOk 30
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_4 :
    m9t07p_03bbba_odBoxOk 30
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_5 :
    m9t07p_03bbba_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_6 :
    m9t07p_03bbba_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_7 :
    m9t07p_03bbba_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_8 :
    m9t07p_03bbba_odBoxOk 30
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_9 :
    m9t07p_03bbba_odBoxOk 30
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_10 :
    m9t07p_03bbba_odBoxOk 30
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_11 :
    m9t07p_03bbba_odBoxOk 30
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_12 :
    m9t07p_03bbba_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_13 :
    m9t07p_03bbba_odBoxOk 30
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_14 :
    m9t07p_03bbba_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_15 :
    m9t07p_03bbba_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_16 :
    m9t07p_03bbba_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_17 :
    m9t07p_03bbba_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_18 :
    m9t07p_03bbba_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_19 :
    m9t07p_03bbba_odBoxOk 30
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_20 :
    m9t07p_03bbba_odBoxOk 30
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 30
      48 1 31 1 m9t07p_03bbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od30_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od31_0 :
    m9t07p_03bbba_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_1 :
    m9t07p_03bbba_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_2 :
    m9t07p_03bbba_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_3 :
    m9t07p_03bbba_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_4 :
    m9t07p_03bbba_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_5 :
    m9t07p_03bbba_odBoxOk 31
      ⟨137, 141, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_6 :
    m9t07p_03bbba_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_7 :
    m9t07p_03bbba_odBoxOk 31
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_8 :
    m9t07p_03bbba_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_9 :
    m9t07p_03bbba_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_10 :
    m9t07p_03bbba_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_11 :
    m9t07p_03bbba_odBoxOk 31
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_12 :
    m9t07p_03bbba_odBoxOk 31
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_13 :
    m9t07p_03bbba_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_14 :
    m9t07p_03bbba_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_15 :
    m9t07p_03bbba_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_16 :
    m9t07p_03bbba_odBoxOk 31
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_17 :
    m9t07p_03bbba_odBoxOk 31
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 31
      48 1 32 1 m9t07p_03bbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od31_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od32_0 :
    m9t07p_03bbba_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_1 :
    m9t07p_03bbba_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_2 :
    m9t07p_03bbba_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_3 :
    m9t07p_03bbba_odBoxOk 32
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_4 :
    m9t07p_03bbba_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_5 :
    m9t07p_03bbba_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_6 :
    m9t07p_03bbba_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_7 :
    m9t07p_03bbba_odBoxOk 32
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_8 :
    m9t07p_03bbba_odBoxOk 32
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_9 :
    m9t07p_03bbba_odBoxOk 32
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_10 :
    m9t07p_03bbba_odBoxOk 32
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_11 :
    m9t07p_03bbba_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_12 :
    m9t07p_03bbba_odBoxOk 32
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_13 :
    m9t07p_03bbba_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_14 :
    m9t07p_03bbba_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_15 :
    m9t07p_03bbba_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_16 :
    m9t07p_03bbba_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_17 :
    m9t07p_03bbba_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_18 :
    m9t07p_03bbba_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 32
      48 1 33 1 m9t07p_03bbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od32_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od33_0 :
    m9t07p_03bbba_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_1 :
    m9t07p_03bbba_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_2 :
    m9t07p_03bbba_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_3 :
    m9t07p_03bbba_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_4 :
    m9t07p_03bbba_odBoxOk 33
      ⟨143, 147, 4, 13, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_5 :
    m9t07p_03bbba_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_6 :
    m9t07p_03bbba_odBoxOk 33
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_7 :
    m9t07p_03bbba_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_8 :
    m9t07p_03bbba_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_9 :
    m9t07p_03bbba_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_10 :
    m9t07p_03bbba_odBoxOk 33
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_11 :
    m9t07p_03bbba_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_12 :
    m9t07p_03bbba_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_13 :
    m9t07p_03bbba_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_14 :
    m9t07p_03bbba_odBoxOk 33
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_15 :
    m9t07p_03bbba_odBoxOk 33
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 33
      48 1 34 1 m9t07p_03bbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od34_0 :
    m9t07p_03bbba_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_1 :
    m9t07p_03bbba_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_2 :
    m9t07p_03bbba_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_3 :
    m9t07p_03bbba_odBoxOk 34
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_4 :
    m9t07p_03bbba_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_5 :
    m9t07p_03bbba_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_6 :
    m9t07p_03bbba_odBoxOk 34
      ⟨151, 155, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_7 :
    m9t07p_03bbba_odBoxOk 34
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_8 :
    m9t07p_03bbba_odBoxOk 34
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_9 :
    m9t07p_03bbba_odBoxOk 34
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_10 :
    m9t07p_03bbba_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_11 :
    m9t07p_03bbba_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_12 :
    m9t07p_03bbba_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_13 :
    m9t07p_03bbba_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_14 :
    m9t07p_03bbba_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_15 :
    m9t07p_03bbba_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 34
      48 1 35 1 m9t07p_03bbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od34_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od35_0 :
    m9t07p_03bbba_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_1 :
    m9t07p_03bbba_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_2 :
    m9t07p_03bbba_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_3 :
    m9t07p_03bbba_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_4 :
    m9t07p_03bbba_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_5 :
    m9t07p_03bbba_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_6 :
    m9t07p_03bbba_odBoxOk 35
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_7 :
    m9t07p_03bbba_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_8 :
    m9t07p_03bbba_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_9 :
    m9t07p_03bbba_odBoxOk 35
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_10 :
    m9t07p_03bbba_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_11 :
    m9t07p_03bbba_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_12 :
    m9t07p_03bbba_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_13 :
    m9t07p_03bbba_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 35
      48 1 36 1 m9t07p_03bbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od36_0 :
    m9t07p_03bbba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_1 :
    m9t07p_03bbba_odBoxOk 36
      ⟨75, 76, 2, 11, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_2 :
    m9t07p_03bbba_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_3 :
    m9t07p_03bbba_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_4 :
    m9t07p_03bbba_odBoxOk 36
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_5 :
    m9t07p_03bbba_odBoxOk 36
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_6 :
    m9t07p_03bbba_odBoxOk 36
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_7 :
    m9t07p_03bbba_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_8 :
    m9t07p_03bbba_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_9 :
    m9t07p_03bbba_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_10 :
    m9t07p_03bbba_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_11 :
    m9t07p_03bbba_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_12 :
    m9t07p_03bbba_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 36
      48 1 37 1 m9t07p_03bbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od36_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od37_0 :
    m9t07p_03bbba_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_1 :
    m9t07p_03bbba_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_2 :
    m9t07p_03bbba_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_3 :
    m9t07p_03bbba_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_4 :
    m9t07p_03bbba_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_5 :
    m9t07p_03bbba_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_6 :
    m9t07p_03bbba_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_7 :
    m9t07p_03bbba_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_8 :
    m9t07p_03bbba_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_9 :
    m9t07p_03bbba_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_10 :
    m9t07p_03bbba_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 37
      48 1 38 1 m9t07p_03bbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od38_0 :
    m9t07p_03bbba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_1 :
    m9t07p_03bbba_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_2 :
    m9t07p_03bbba_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_3 :
    m9t07p_03bbba_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_4 :
    m9t07p_03bbba_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_5 :
    m9t07p_03bbba_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_6 :
    m9t07p_03bbba_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_7 :
    m9t07p_03bbba_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_8 :
    m9t07p_03bbba_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_9 :
    m9t07p_03bbba_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_10 :
    m9t07p_03bbba_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 38
      48 1 39 1 m9t07p_03bbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od38_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od39_0 :
    m9t07p_03bbba_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_1 :
    m9t07p_03bbba_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_2 :
    m9t07p_03bbba_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_3 :
    m9t07p_03bbba_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_4 :
    m9t07p_03bbba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_5 :
    m9t07p_03bbba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_6 :
    m9t07p_03bbba_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_7 :
    m9t07p_03bbba_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_8 :
    m9t07p_03bbba_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 39
      48 1 40 1 m9t07p_03bbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od40_0 :
    m9t07p_03bbba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_1 :
    m9t07p_03bbba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_2 :
    m9t07p_03bbba_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_3 :
    m9t07p_03bbba_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_4 :
    m9t07p_03bbba_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_5 :
    m9t07p_03bbba_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_6 :
    m9t07p_03bbba_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_7 :
    m9t07p_03bbba_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_8 :
    m9t07p_03bbba_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 40
      48 1 41 1 m9t07p_03bbba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od40_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od41_0 :
    m9t07p_03bbba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_1 :
    m9t07p_03bbba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_2 :
    m9t07p_03bbba_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_3 :
    m9t07p_03bbba_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_4 :
    m9t07p_03bbba_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_5 :
    m9t07p_03bbba_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_6 :
    m9t07p_03bbba_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 41
      48 1 42 1 m9t07p_03bbba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od42_0 :
    m9t07p_03bbba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_1 :
    m9t07p_03bbba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_2 :
    m9t07p_03bbba_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_3 :
    m9t07p_03bbba_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_4 :
    m9t07p_03bbba_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_5 :
    m9t07p_03bbba_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_6 :
    m9t07p_03bbba_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 42
      48 1 43 1 m9t07p_03bbba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od42_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od43_0 :
    m9t07p_03bbba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_1 :
    m9t07p_03bbba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_2 :
    m9t07p_03bbba_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_3 :
    m9t07p_03bbba_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_4 :
    m9t07p_03bbba_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_5 :
    m9t07p_03bbba_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 43
      48 1 44 1 m9t07p_03bbba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od44_0 :
    m9t07p_03bbba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od44_1 :
    m9t07p_03bbba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od44_2 :
    m9t07p_03bbba_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od44_3 :
    m9t07p_03bbba_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od44_4 :
    m9t07p_03bbba_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 44
      48 1 45 1 m9t07p_03bbba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od44_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od45_0 :
    m9t07p_03bbba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od45_1 :
    m9t07p_03bbba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od45_2 :
    m9t07p_03bbba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 45
      48 1 46 1 m9t07p_03bbba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_od46_0 :
    m9t07p_03bbba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od46_1 :
    m9t07p_03bbba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 46
      48 1 47 1 m9t07p_03bbba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000
      48 1 m9t07p_03bbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t07p_03bbba_od0_ok
  | 1 => exact m9t07p_03bbba_od1_ok
  | 2 => exact m9t07p_03bbba_od2_ok
  | 3 => exact m9t07p_03bbba_od3_ok
  | 4 => exact m9t07p_03bbba_od4_ok
  | 5 => exact m9t07p_03bbba_od5_ok
  | 6 => exact m9t07p_03bbba_od6_ok
  | 7 => exact m9t07p_03bbba_od7_ok
  | 8 => exact m9t07p_03bbba_od8_ok
  | 9 => exact m9t07p_03bbba_od9_ok
  | 10 => exact m9t07p_03bbba_od10_ok
  | 11 => exact m9t07p_03bbba_od11_ok
  | 12 => exact m9t07p_03bbba_od12_ok
  | 13 => exact m9t07p_03bbba_od13_ok
  | 14 => exact m9t07p_03bbba_od14_ok
  | 15 => exact m9t07p_03bbba_od15_ok
  | 16 => exact m9t07p_03bbba_od16_ok
  | 17 => exact m9t07p_03bbba_od17_ok
  | 18 => exact m9t07p_03bbba_od18_ok
  | 19 => exact m9t07p_03bbba_od19_ok
  | 20 => exact m9t07p_03bbba_od20_ok
  | 21 => exact m9t07p_03bbba_od21_ok
  | 22 => exact m9t07p_03bbba_od22_ok
  | 23 => exact m9t07p_03bbba_od23_ok
  | 24 => exact m9t07p_03bbba_od24_ok
  | 25 => exact m9t07p_03bbba_od25_ok
  | 26 => exact m9t07p_03bbba_od26_ok
  | 27 => exact m9t07p_03bbba_od27_ok
  | 28 => exact m9t07p_03bbba_od28_ok
  | 29 => exact m9t07p_03bbba_od29_ok
  | 30 => exact m9t07p_03bbba_od30_ok
  | 31 => exact m9t07p_03bbba_od31_ok
  | 32 => exact m9t07p_03bbba_od32_ok
  | 33 => exact m9t07p_03bbba_od33_ok
  | 34 => exact m9t07p_03bbba_od34_ok
  | 35 => exact m9t07p_03bbba_od35_ok
  | 36 => exact m9t07p_03bbba_od36_ok
  | 37 => exact m9t07p_03bbba_od37_ok
  | 38 => exact m9t07p_03bbba_od38_ok
  | 39 => exact m9t07p_03bbba_od39_ok
  | 40 => exact m9t07p_03bbba_od40_ok
  | 41 => exact m9t07p_03bbba_od41_ok
  | 42 => exact m9t07p_03bbba_od42_ok
  | 43 => exact m9t07p_03bbba_od43_ok
  | 44 => exact m9t07p_03bbba_od44_ok
  | 45 => exact m9t07p_03bbba_od45_ok
  | 46 => exact m9t07p_03bbba_od46_ok
  | _ + 47 => simp [m9t07p_03bbba_oddSpins] at hℓ

theorem m9t07p_03bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4134 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4135 : ℝ) / 8000)
    (he0 : (11178 : ℝ) / 8000 ≤ de) (he1 : de ≤ (11180 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t07p_03bbba_excluded_of_parts
    m9t07p_03bbba_coneE_ok m9t07p_03bbba_coneP_ok m9t07p_03bbba_coneN_ok
    m9t07p_03bbba_even_ok
    m9t07p_03bbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
