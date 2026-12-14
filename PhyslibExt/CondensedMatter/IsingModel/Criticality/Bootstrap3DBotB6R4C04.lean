/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Odd14

/-!
# Mixed Odd (Final) for `[0.51735,0.5177]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [27..46]` for `b6r4c_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_04_od27_0 :
    b6r4c_04_odBoxOk 27
      ⟨112, 113, 4, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_1 :
    b6r4c_04_odBoxOk 27
      ⟨113, 114, 4, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_2 :
    b6r4c_04_odBoxOk 27
      ⟨114, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_3 :
    b6r4c_04_odBoxOk 27
      ⟨115, 117, 4, 20, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_4 :
    b6r4c_04_odBoxOk 27
      ⟨117, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_5 :
    b6r4c_04_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_6 :
    b6r4c_04_odBoxOk 27
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_7 :
    b6r4c_04_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_8 :
    b6r4c_04_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_9 :
    b6r4c_04_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_10 :
    b6r4c_04_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_11 :
    b6r4c_04_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_12 :
    b6r4c_04_odBoxOk 27
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_13 :
    b6r4c_04_odBoxOk 27
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_14 :
    b6r4c_04_odBoxOk 27
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_15 :
    b6r4c_04_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_16 :
    b6r4c_04_odBoxOk 27
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_17 :
    b6r4c_04_odBoxOk 27
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_18 :
    b6r4c_04_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_19 :
    b6r4c_04_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_20 :
    b6r4c_04_odBoxOk 27
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_21 :
    b6r4c_04_odBoxOk 27
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_22 :
    b6r4c_04_odBoxOk 27
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_23 :
    b6r4c_04_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_24 :
    b6r4c_04_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_25 :
    b6r4c_04_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_26 :
    b6r4c_04_odBoxOk 27
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_27 :
    b6r4c_04_odBoxOk 27
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 27
      48 1 28 1 b6r4c_04_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od27_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od28_0 :
    b6r4c_04_odBoxOk 28
      ⟨116, 117, 4, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_1 :
    b6r4c_04_odBoxOk 28
      ⟨117, 119, 4, 19, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_2 :
    b6r4c_04_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_3 :
    b6r4c_04_odBoxOk 28
      ⟨121, 123, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_4 :
    b6r4c_04_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_5 :
    b6r4c_04_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_6 :
    b6r4c_04_odBoxOk 28
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_7 :
    b6r4c_04_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_8 :
    b6r4c_04_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_9 :
    b6r4c_04_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_10 :
    b6r4c_04_odBoxOk 28
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_11 :
    b6r4c_04_odBoxOk 28
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_12 :
    b6r4c_04_odBoxOk 28
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_13 :
    b6r4c_04_odBoxOk 28
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_14 :
    b6r4c_04_odBoxOk 28
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_15 :
    b6r4c_04_odBoxOk 28
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_16 :
    b6r4c_04_odBoxOk 28
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_17 :
    b6r4c_04_odBoxOk 28
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_18 :
    b6r4c_04_odBoxOk 28
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_19 :
    b6r4c_04_odBoxOk 28
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_20 :
    b6r4c_04_odBoxOk 28
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_21 :
    b6r4c_04_odBoxOk 28
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_22 :
    b6r4c_04_odBoxOk 28
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_23 :
    b6r4c_04_odBoxOk 28
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_24 :
    b6r4c_04_odBoxOk 28
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 28
      48 1 29 1 b6r4c_04_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od28_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od29_0 :
    b6r4c_04_odBoxOk 29
      ⟨60, 61, 2, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_1 :
    b6r4c_04_odBoxOk 29
      ⟨122, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_2 :
    b6r4c_04_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_3 :
    b6r4c_04_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_4 :
    b6r4c_04_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_5 :
    b6r4c_04_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_6 :
    b6r4c_04_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_7 :
    b6r4c_04_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_8 :
    b6r4c_04_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_9 :
    b6r4c_04_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_10 :
    b6r4c_04_odBoxOk 29
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_11 :
    b6r4c_04_odBoxOk 29
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_12 :
    b6r4c_04_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_13 :
    b6r4c_04_odBoxOk 29
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_14 :
    b6r4c_04_odBoxOk 29
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_15 :
    b6r4c_04_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_16 :
    b6r4c_04_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_17 :
    b6r4c_04_odBoxOk 29
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_18 :
    b6r4c_04_odBoxOk 29
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_19 :
    b6r4c_04_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_20 :
    b6r4c_04_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_21 :
    b6r4c_04_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_22 :
    b6r4c_04_odBoxOk 29
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_23 :
    b6r4c_04_odBoxOk 29
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 29
      48 1 30 1 b6r4c_04_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od29_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od30_0 :
    b6r4c_04_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_1 :
    b6r4c_04_odBoxOk 30
      ⟨126, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_2 :
    b6r4c_04_odBoxOk 30
      ⟨127, 129, 4, 17, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_3 :
    b6r4c_04_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_4 :
    b6r4c_04_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_5 :
    b6r4c_04_odBoxOk 30
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_6 :
    b6r4c_04_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_7 :
    b6r4c_04_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_8 :
    b6r4c_04_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_9 :
    b6r4c_04_odBoxOk 30
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_10 :
    b6r4c_04_odBoxOk 30
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_11 :
    b6r4c_04_odBoxOk 30
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_12 :
    b6r4c_04_odBoxOk 30
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_13 :
    b6r4c_04_odBoxOk 30
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_14 :
    b6r4c_04_odBoxOk 30
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_15 :
    b6r4c_04_odBoxOk 30
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_16 :
    b6r4c_04_odBoxOk 30
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_17 :
    b6r4c_04_odBoxOk 30
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_18 :
    b6r4c_04_odBoxOk 30
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_19 :
    b6r4c_04_odBoxOk 30
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_20 :
    b6r4c_04_odBoxOk 30
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_21 :
    b6r4c_04_odBoxOk 30
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_22 :
    b6r4c_04_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 30
      48 1 31 1 b6r4c_04_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od30_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od31_0 :
    b6r4c_04_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_1 :
    b6r4c_04_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_2 :
    b6r4c_04_odBoxOk 31
      ⟨131, 133, 4, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_3 :
    b6r4c_04_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_4 :
    b6r4c_04_odBoxOk 31
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_5 :
    b6r4c_04_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_6 :
    b6r4c_04_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_7 :
    b6r4c_04_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_8 :
    b6r4c_04_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_9 :
    b6r4c_04_odBoxOk 31
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_10 :
    b6r4c_04_odBoxOk 31
      ⟨147, 151, 4, 12, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_11 :
    b6r4c_04_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_12 :
    b6r4c_04_odBoxOk 31
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_13 :
    b6r4c_04_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_14 :
    b6r4c_04_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_15 :
    b6r4c_04_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_16 :
    b6r4c_04_odBoxOk 31
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_17 :
    b6r4c_04_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_18 :
    b6r4c_04_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_19 :
    b6r4c_04_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_20 :
    b6r4c_04_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 31
      48 1 32 1 b6r4c_04_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od31_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od32_0 :
    b6r4c_04_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_1 :
    b6r4c_04_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_2 :
    b6r4c_04_odBoxOk 32
      ⟨135, 137, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_3 :
    b6r4c_04_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_4 :
    b6r4c_04_odBoxOk 32
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_5 :
    b6r4c_04_odBoxOk 32
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_6 :
    b6r4c_04_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_7 :
    b6r4c_04_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_8 :
    b6r4c_04_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_9 :
    b6r4c_04_odBoxOk 32
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_10 :
    b6r4c_04_odBoxOk 32
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_11 :
    b6r4c_04_odBoxOk 32
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_12 :
    b6r4c_04_odBoxOk 32
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_13 :
    b6r4c_04_odBoxOk 32
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_14 :
    b6r4c_04_odBoxOk 32
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_15 :
    b6r4c_04_odBoxOk 32
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_16 :
    b6r4c_04_odBoxOk 32
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_17 :
    b6r4c_04_odBoxOk 32
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_18 :
    b6r4c_04_odBoxOk 32
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_19 :
    b6r4c_04_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 32
      48 1 33 1 b6r4c_04_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od32_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od33_0 :
    b6r4c_04_odBoxOk 33
      ⟨68, 69, 2, 14, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_1 :
    b6r4c_04_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_2 :
    b6r4c_04_odBoxOk 33
      ⟨139, 141, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_3 :
    b6r4c_04_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_4 :
    b6r4c_04_odBoxOk 33
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_5 :
    b6r4c_04_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_6 :
    b6r4c_04_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_7 :
    b6r4c_04_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_8 :
    b6r4c_04_odBoxOk 33
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_9 :
    b6r4c_04_odBoxOk 33
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_10 :
    b6r4c_04_odBoxOk 33
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_11 :
    b6r4c_04_odBoxOk 33
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_12 :
    b6r4c_04_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_13 :
    b6r4c_04_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_14 :
    b6r4c_04_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_15 :
    b6r4c_04_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_16 :
    b6r4c_04_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_17 :
    b6r4c_04_odBoxOk 33
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_18 :
    b6r4c_04_odBoxOk 33
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 33
      48 1 34 1 b6r4c_04_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od33_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od34_0 :
    b6r4c_04_odBoxOk 34
      ⟨70, 71, 2, 13, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_1 :
    b6r4c_04_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_2 :
    b6r4c_04_odBoxOk 34
      ⟨143, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_3 :
    b6r4c_04_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_4 :
    b6r4c_04_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_5 :
    b6r4c_04_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_6 :
    b6r4c_04_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_7 :
    b6r4c_04_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_8 :
    b6r4c_04_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_9 :
    b6r4c_04_odBoxOk 34
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_10 :
    b6r4c_04_odBoxOk 34
      ⟨159, 163, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_11 :
    b6r4c_04_odBoxOk 34
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_12 :
    b6r4c_04_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_13 :
    b6r4c_04_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_14 :
    b6r4c_04_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_15 :
    b6r4c_04_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_16 :
    b6r4c_04_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_17 :
    b6r4c_04_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 34
      48 1 35 1 b6r4c_04_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od34_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od35_0 :
    b6r4c_04_odBoxOk 35
      ⟨72, 73, 2, 12, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_1 :
    b6r4c_04_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_2 :
    b6r4c_04_odBoxOk 35
      ⟨147, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_3 :
    b6r4c_04_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_4 :
    b6r4c_04_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_5 :
    b6r4c_04_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_6 :
    b6r4c_04_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_7 :
    b6r4c_04_odBoxOk 35
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_8 :
    b6r4c_04_odBoxOk 35
      ⟨159, 163, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_9 :
    b6r4c_04_odBoxOk 35
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_10 :
    b6r4c_04_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_11 :
    b6r4c_04_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_12 :
    b6r4c_04_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_13 :
    b6r4c_04_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_14 :
    b6r4c_04_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_15 :
    b6r4c_04_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 35
      48 1 36 1 b6r4c_04_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od35_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od36_0 :
    b6r4c_04_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_1 :
    b6r4c_04_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_2 :
    b6r4c_04_odBoxOk 36
      ⟨151, 153, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_3 :
    b6r4c_04_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_4 :
    b6r4c_04_odBoxOk 36
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_5 :
    b6r4c_04_odBoxOk 36
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_6 :
    b6r4c_04_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_7 :
    b6r4c_04_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_8 :
    b6r4c_04_odBoxOk 36
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_9 :
    b6r4c_04_odBoxOk 36
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_10 :
    b6r4c_04_odBoxOk 36
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_11 :
    b6r4c_04_odBoxOk 36
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_12 :
    b6r4c_04_odBoxOk 36
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_13 :
    b6r4c_04_odBoxOk 36
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_14 :
    b6r4c_04_odBoxOk 36
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_15 :
    b6r4c_04_odBoxOk 36
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 36
      48 1 37 1 b6r4c_04_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od36_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od37_0 :
    b6r4c_04_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_1 :
    b6r4c_04_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_2 :
    b6r4c_04_odBoxOk 37
      ⟨155, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_3 :
    b6r4c_04_odBoxOk 37
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_4 :
    b6r4c_04_odBoxOk 37
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_5 :
    b6r4c_04_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_6 :
    b6r4c_04_odBoxOk 37
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_7 :
    b6r4c_04_odBoxOk 37
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_8 :
    b6r4c_04_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_9 :
    b6r4c_04_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_10 :
    b6r4c_04_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_11 :
    b6r4c_04_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_12 :
    b6r4c_04_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_13 :
    b6r4c_04_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 37
      48 1 38 1 b6r4c_04_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od37_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od38_0 :
    b6r4c_04_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_1 :
    b6r4c_04_odBoxOk 38
      ⟨158, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_2 :
    b6r4c_04_odBoxOk 38
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_3 :
    b6r4c_04_odBoxOk 38
      ⟨161, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_4 :
    b6r4c_04_odBoxOk 38
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_5 :
    b6r4c_04_odBoxOk 38
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_6 :
    b6r4c_04_odBoxOk 38
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_7 :
    b6r4c_04_odBoxOk 38
      ⟨169, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_8 :
    b6r4c_04_odBoxOk 38
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_9 :
    b6r4c_04_odBoxOk 38
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_10 :
    b6r4c_04_odBoxOk 38
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_11 :
    b6r4c_04_odBoxOk 38
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_12 :
    b6r4c_04_odBoxOk 38
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 38
      48 1 39 1 b6r4c_04_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od38_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od39_0 :
    b6r4c_04_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_1 :
    b6r4c_04_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_2 :
    b6r4c_04_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_3 :
    b6r4c_04_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_4 :
    b6r4c_04_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_5 :
    b6r4c_04_odBoxOk 39
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_6 :
    b6r4c_04_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_7 :
    b6r4c_04_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_8 :
    b6r4c_04_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_9 :
    b6r4c_04_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_10 :
    b6r4c_04_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 39
      48 1 40 1 b6r4c_04_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od39_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od40_0 :
    b6r4c_04_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_1 :
    b6r4c_04_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_2 :
    b6r4c_04_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_3 :
    b6r4c_04_odBoxOk 40
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_4 :
    b6r4c_04_odBoxOk 40
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_5 :
    b6r4c_04_odBoxOk 40
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_6 :
    b6r4c_04_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_7 :
    b6r4c_04_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_8 :
    b6r4c_04_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_9 :
    b6r4c_04_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 40
      48 1 41 1 b6r4c_04_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od40_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od41_0 :
    b6r4c_04_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_1 :
    b6r4c_04_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_2 :
    b6r4c_04_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_3 :
    b6r4c_04_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_4 :
    b6r4c_04_odBoxOk 41
      ⟨175, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_5 :
    b6r4c_04_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_6 :
    b6r4c_04_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_7 :
    b6r4c_04_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_8 :
    b6r4c_04_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 41
      48 1 42 1 b6r4c_04_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od41_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od42_0 :
    b6r4c_04_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_1 :
    b6r4c_04_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_2 :
    b6r4c_04_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_3 :
    b6r4c_04_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_4 :
    b6r4c_04_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_5 :
    b6r4c_04_odBoxOk 42
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_6 :
    b6r4c_04_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_7 :
    b6r4c_04_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 42
      48 1 43 1 b6r4c_04_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od42_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od43_0 :
    b6r4c_04_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_1 :
    b6r4c_04_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_2 :
    b6r4c_04_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_3 :
    b6r4c_04_odBoxOk 43
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_4 :
    b6r4c_04_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_5 :
    b6r4c_04_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 43
      48 1 44 1 b6r4c_04_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od44_0 :
    b6r4c_04_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_1 :
    b6r4c_04_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_2 :
    b6r4c_04_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_3 :
    b6r4c_04_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_4 :
    b6r4c_04_odBoxOk 44
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_5 :
    b6r4c_04_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 44
      48 1 45 1 b6r4c_04_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od44_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od45_0 :
    b6r4c_04_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od45_1 :
    b6r4c_04_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od45_2 :
    b6r4c_04_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od45_3 :
    b6r4c_04_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 45
      48 1 46 1 b6r4c_04_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_od46_0 :
    b6r4c_04_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od46_1 :
    b6r4c_04_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 46
      48 1 47 1 b6r4c_04_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_04_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000
      48 1 b6r4c_04_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6r4c_04_od0_ok
  | 1 => exact b6r4c_04_od1_ok
  | 2 => exact b6r4c_04_od2_ok
  | 3 => exact b6r4c_04_od3_ok
  | 4 => exact b6r4c_04_od4_ok
  | 5 => exact b6r4c_04_od5_ok
  | 6 => exact b6r4c_04_od6_ok
  | 7 => exact b6r4c_04_od7_ok
  | 8 => exact b6r4c_04_od8_ok
  | 9 => exact b6r4c_04_od9_ok
  | 10 => exact b6r4c_04_od10_ok
  | 11 => exact b6r4c_04_od11_ok
  | 12 => exact b6r4c_04_od12_ok
  | 13 => exact b6r4c_04_od13_ok
  | 14 => exact b6r4c_04_od14_ok
  | 15 => exact b6r4c_04_od15_ok
  | 16 => exact b6r4c_04_od16_ok
  | 17 => exact b6r4c_04_od17_ok
  | 18 => exact b6r4c_04_od18_ok
  | 19 => exact b6r4c_04_od19_ok
  | 20 => exact b6r4c_04_od20_ok
  | 21 => exact b6r4c_04_od21_ok
  | 22 => exact b6r4c_04_od22_ok
  | 23 => exact b6r4c_04_od23_ok
  | 24 => exact b6r4c_04_od24_ok
  | 25 => exact b6r4c_04_od25_ok
  | 26 => exact b6r4c_04_od26_ok
  | 27 => exact b6r4c_04_od27_ok
  | 28 => exact b6r4c_04_od28_ok
  | 29 => exact b6r4c_04_od29_ok
  | 30 => exact b6r4c_04_od30_ok
  | 31 => exact b6r4c_04_od31_ok
  | 32 => exact b6r4c_04_od32_ok
  | 33 => exact b6r4c_04_od33_ok
  | 34 => exact b6r4c_04_od34_ok
  | 35 => exact b6r4c_04_od35_ok
  | 36 => exact b6r4c_04_od36_ok
  | 37 => exact b6r4c_04_od37_ok
  | 38 => exact b6r4c_04_od38_ok
  | 39 => exact b6r4c_04_od39_ok
  | 40 => exact b6r4c_04_od40_ok
  | 41 => exact b6r4c_04_od41_ok
  | 42 => exact b6r4c_04_od42_ok
  | 43 => exact b6r4c_04_od43_ok
  | 44 => exact b6r4c_04_od44_ok
  | 45 => exact b6r4c_04_od45_ok
  | 46 => exact b6r4c_04_od46_ok
  | _ + 47 => simp [b6r4c_04_oddSpins] at hℓ

theorem b6r4c_04_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10347 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10354 : ℝ) / 20000)
    (he0 : (27976 : ℝ) / 20000 ≤ de) (he1 : de ≤ (27980 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r4c_04_excluded_of_parts
    b6r4c_04_coneE_ok b6r4c_04_coneP_ok b6r4c_04_coneN_ok
    b6r4c_04_even_ok
    b6r4c_04_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
