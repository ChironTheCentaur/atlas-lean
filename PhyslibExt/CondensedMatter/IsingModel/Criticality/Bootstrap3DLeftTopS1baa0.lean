/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Sp10

/-!
# Single Spin Final for `[0.5015, 0.5016875] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [52..68]` for `ltS1baa0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa0_sp52_0 :
    ltS1baa0_boxOk 52 ⟨212, 213, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_1 :
    ltS1baa0_boxOk 52 ⟨213, 214, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_2 :
    ltS1baa0_boxOk 52 ⟨214, 215, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_3 :
    ltS1baa0_boxOk 52 ⟨215, 216, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_4 :
    ltS1baa0_boxOk 52 ⟨108, 109, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_5 :
    ltS1baa0_boxOk 52 ⟨109, 110, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_6 :
    ltS1baa0_boxOk 52 ⟨110, 111, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_7 :
    ltS1baa0_boxOk 52 ⟨111, 112, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_8 :
    ltS1baa0_boxOk 52 ⟨112, 113, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_9 :
    ltS1baa0_boxOk 52 ⟨113, 114, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_10 :
    ltS1baa0_boxOk 52 ⟨114, 115, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_11 :
    ltS1baa0_boxOk 52 ⟨115, 117, 2, 7, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_12 :
    ltS1baa0_boxOk 52 ⟨117, 119, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_13 :
    ltS1baa0_boxOk 52 ⟨119, 121, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_14 :
    ltS1baa0_boxOk 52 ⟨121, 123, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_15 :
    ltS1baa0_boxOk 52 ⟨123, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_16 :
    ltS1baa0_boxOk 52 ⟨125, 127, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_17 :
    ltS1baa0_boxOk 52 ⟨127, 129, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_18 :
    ltS1baa0_boxOk 52 ⟨129, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_19 :
    ltS1baa0_boxOk 52 ⟨131, 133, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_20 :
    ltS1baa0_boxOk 52 ⟨133, 137, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_21 :
    ltS1baa0_boxOk 52 ⟨137, 140, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      52 70 1 53 1 ltS1baa0_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp52_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp54_0 :
    ltS1baa0_boxOk 54 ⟨220, 221, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_1 :
    ltS1baa0_boxOk 54 ⟨221, 222, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_2 :
    ltS1baa0_boxOk 54 ⟨222, 223, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_3 :
    ltS1baa0_boxOk 54 ⟨223, 224, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_4 :
    ltS1baa0_boxOk 54 ⟨112, 113, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_5 :
    ltS1baa0_boxOk 54 ⟨113, 114, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_6 :
    ltS1baa0_boxOk 54 ⟨114, 115, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_7 :
    ltS1baa0_boxOk 54 ⟨115, 116, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_8 :
    ltS1baa0_boxOk 54 ⟨116, 117, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_9 :
    ltS1baa0_boxOk 54 ⟨117, 118, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_10 :
    ltS1baa0_boxOk 54 ⟨118, 119, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_11 :
    ltS1baa0_boxOk 54 ⟨119, 121, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_12 :
    ltS1baa0_boxOk 54 ⟨121, 123, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_13 :
    ltS1baa0_boxOk 54 ⟨123, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_14 :
    ltS1baa0_boxOk 54 ⟨125, 127, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_15 :
    ltS1baa0_boxOk 54 ⟨127, 129, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_16 :
    ltS1baa0_boxOk 54 ⟨129, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_17 :
    ltS1baa0_boxOk 54 ⟨131, 133, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_18 :
    ltS1baa0_boxOk 54 ⟨133, 135, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_19 :
    ltS1baa0_boxOk 54 ⟨135, 139, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_20 :
    ltS1baa0_boxOk 54 ⟨139, 140, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      54 70 1 55 1 ltS1baa0_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp54_20 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp56_0 :
    ltS1baa0_boxOk 56 ⟨228, 229, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_1 :
    ltS1baa0_boxOk 56 ⟨229, 230, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_2 :
    ltS1baa0_boxOk 56 ⟨230, 231, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_3 :
    ltS1baa0_boxOk 56 ⟨231, 232, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_4 :
    ltS1baa0_boxOk 56 ⟨116, 117, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_5 :
    ltS1baa0_boxOk 56 ⟨117, 118, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_6 :
    ltS1baa0_boxOk 56 ⟨118, 119, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_7 :
    ltS1baa0_boxOk 56 ⟨119, 120, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_8 :
    ltS1baa0_boxOk 56 ⟨120, 121, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_9 :
    ltS1baa0_boxOk 56 ⟨121, 122, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_10 :
    ltS1baa0_boxOk 56 ⟨61, 62, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_11 :
    ltS1baa0_boxOk 56 ⟨62, 63, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_12 :
    ltS1baa0_boxOk 56 ⟨63, 64, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_13 :
    ltS1baa0_boxOk 56 ⟨64, 65, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_14 :
    ltS1baa0_boxOk 56 ⟨65, 66, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_15 :
    ltS1baa0_boxOk 56 ⟨66, 67, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_16 :
    ltS1baa0_boxOk 56 ⟨67, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_17 :
    ltS1baa0_boxOk 56 ⟨68, 69, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_18 :
    ltS1baa0_boxOk 56 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      56 70 1 57 1 ltS1baa0_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp56_18 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp58_0 :
    ltS1baa0_boxOk 58 ⟨236, 237, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_1 :
    ltS1baa0_boxOk 58 ⟨237, 238, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_2 :
    ltS1baa0_boxOk 58 ⟨238, 239, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_3 :
    ltS1baa0_boxOk 58 ⟨239, 241, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_4 :
    ltS1baa0_boxOk 58 ⟨241, 243, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_5 :
    ltS1baa0_boxOk 58 ⟨243, 245, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_6 :
    ltS1baa0_boxOk 58 ⟨245, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_7 :
    ltS1baa0_boxOk 58 ⟨247, 249, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_8 :
    ltS1baa0_boxOk 58 ⟨249, 251, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_9 :
    ltS1baa0_boxOk 58 ⟨251, 253, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_10 :
    ltS1baa0_boxOk 58 ⟨253, 257, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_11 :
    ltS1baa0_boxOk 58 ⟨257, 261, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_12 :
    ltS1baa0_boxOk 58 ⟨261, 265, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_13 :
    ltS1baa0_boxOk 58 ⟨265, 269, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_14 :
    ltS1baa0_boxOk 58 ⟨269, 273, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_15 :
    ltS1baa0_boxOk 58 ⟨546, 553, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_16 :
    ltS1baa0_boxOk 58 ⟨553, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      58 70 1 59 1 ltS1baa0_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp58_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp60_0 :
    ltS1baa0_boxOk 60 ⟨244, 245, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_1 :
    ltS1baa0_boxOk 60 ⟨245, 246, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_2 :
    ltS1baa0_boxOk 60 ⟨246, 247, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_3 :
    ltS1baa0_boxOk 60 ⟨247, 249, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_4 :
    ltS1baa0_boxOk 60 ⟨249, 251, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_5 :
    ltS1baa0_boxOk 60 ⟨251, 253, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_6 :
    ltS1baa0_boxOk 60 ⟨253, 255, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_7 :
    ltS1baa0_boxOk 60 ⟨255, 257, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_8 :
    ltS1baa0_boxOk 60 ⟨257, 259, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_9 :
    ltS1baa0_boxOk 60 ⟨259, 263, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_10 :
    ltS1baa0_boxOk 60 ⟨263, 267, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_11 :
    ltS1baa0_boxOk 60 ⟨267, 271, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_12 :
    ltS1baa0_boxOk 60 ⟨271, 275, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_13 :
    ltS1baa0_boxOk 60 ⟨275, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp60_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      60 70 1 61 1 ltS1baa0_sp60_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp60_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp62_0 :
    ltS1baa0_boxOk 62 ⟨252, 253, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_1 :
    ltS1baa0_boxOk 62 ⟨253, 254, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_2 :
    ltS1baa0_boxOk 62 ⟨127, 128, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_3 :
    ltS1baa0_boxOk 62 ⟨128, 129, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_4 :
    ltS1baa0_boxOk 62 ⟨129, 130, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_5 :
    ltS1baa0_boxOk 62 ⟨130, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_6 :
    ltS1baa0_boxOk 62 ⟨131, 132, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_7 :
    ltS1baa0_boxOk 62 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_8 :
    ltS1baa0_boxOk 62 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_9 :
    ltS1baa0_boxOk 62 ⟨67, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_10 :
    ltS1baa0_boxOk 62 ⟨68, 69, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_11 :
    ltS1baa0_boxOk 62 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp62_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      62 70 1 63 1 ltS1baa0_sp62_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp62_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp64_0 :
    ltS1baa0_boxOk 64 ⟨260, 261, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_1 :
    ltS1baa0_boxOk 64 ⟨261, 262, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_2 :
    ltS1baa0_boxOk 64 ⟨131, 132, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_3 :
    ltS1baa0_boxOk 64 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_4 :
    ltS1baa0_boxOk 64 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_5 :
    ltS1baa0_boxOk 64 ⟨134, 135, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_6 :
    ltS1baa0_boxOk 64 ⟨135, 136, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_7 :
    ltS1baa0_boxOk 64 ⟨136, 137, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_8 :
    ltS1baa0_boxOk 64 ⟨137, 138, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_9 :
    ltS1baa0_boxOk 64 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp64_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      64 70 1 65 1 ltS1baa0_sp64_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp64_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp66_0 :
    ltS1baa0_boxOk 66 ⟨536, 539, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_1 :
    ltS1baa0_boxOk 66 ⟨539, 542, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_2 :
    ltS1baa0_boxOk 66 ⟨542, 545, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_3 :
    ltS1baa0_boxOk 66 ⟨545, 548, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_4 :
    ltS1baa0_boxOk 66 ⟨548, 551, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_5 :
    ltS1baa0_boxOk 66 ⟨551, 554, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_6 :
    ltS1baa0_boxOk 66 ⟨277, 280, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp66_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      66 70 1 67 1 ltS1baa0_sp66_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp66_6 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp68_0 :
    ltS1baa0_boxOk 68 ⟨276, 277, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp68_1 :
    ltS1baa0_boxOk 68 ⟨277, 278, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp68_2 :
    ltS1baa0_boxOk 68 ⟨278, 279, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp68_3 :
    ltS1baa0_boxOk 68 ⟨279, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp68_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      68 70 1 69 1 ltS1baa0_sp68_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp68_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp68_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp68_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp68_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa0_sp_all_ok :
    (List.range ltS1baa0_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
        ℓ 70 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1baa0_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1baa0_sp2_ok
  | 1 => exact ltS1baa0_sp4_ok
  | 2 => exact ltS1baa0_sp6_ok
  | 3 => exact ltS1baa0_sp8_ok
  | 4 => exact ltS1baa0_sp10_ok
  | 5 => exact ltS1baa0_sp12_ok
  | 6 => exact ltS1baa0_sp14_ok
  | 7 => exact ltS1baa0_sp16_ok
  | 8 => exact ltS1baa0_sp18_ok
  | 9 => exact ltS1baa0_sp20_ok
  | 10 => exact ltS1baa0_sp22_ok
  | 11 => exact ltS1baa0_sp24_ok
  | 12 => exact ltS1baa0_sp26_ok
  | 13 => exact ltS1baa0_sp28_ok
  | 14 => exact ltS1baa0_sp30_ok
  | 15 => exact ltS1baa0_sp32_ok
  | 16 => exact ltS1baa0_sp34_ok
  | 17 => exact ltS1baa0_sp36_ok
  | 18 => exact ltS1baa0_sp38_ok
  | 19 => exact ltS1baa0_sp40_ok
  | 20 => exact ltS1baa0_sp42_ok
  | 21 => exact ltS1baa0_sp44_ok
  | 22 => exact ltS1baa0_sp46_ok
  | 23 => exact ltS1baa0_sp48_ok
  | 24 => exact ltS1baa0_sp50_ok
  | 25 => exact ltS1baa0_sp52_ok
  | 26 => exact ltS1baa0_sp54_ok
  | 27 => exact ltS1baa0_sp56_ok
  | 28 => exact ltS1baa0_sp58_ok
  | 29 => exact ltS1baa0_sp60_ok
  | 30 => exact ltS1baa0_sp62_ok
  | 31 => exact ltS1baa0_sp64_ok
  | 32 => exact ltS1baa0_sp66_ok
  | 33 => exact ltS1baa0_sp68_ok
  | _ + 34 => simp [ltS1baa0_spinSpins] at hidx

theorem ltS1baa0_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8024 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8027 : ℝ) / 16000)
    (he0 : (109 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1baa0_excluded_of_spins ltS1baa0_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
