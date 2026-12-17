/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapSp7

/-!
# Single Spin Final for `[0.5005, 0.501125] (Δ_ε ≥ 1.0897)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..38]` for `ltS1aGap` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aGap_sp26_0 :
    ltS1aGap_boxOk 26 ⟨216, 217, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_1 :
    ltS1aGap_boxOk 26 ⟨217, 218, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_2 :
    ltS1aGap_boxOk 26 ⟨109, 110, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_3 :
    ltS1aGap_boxOk 26 ⟨110, 111, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_4 :
    ltS1aGap_boxOk 26 ⟨111, 112, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_5 :
    ltS1aGap_boxOk 26 ⟨112, 113, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_6 :
    ltS1aGap_boxOk 26 ⟨113, 114, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_7 :
    ltS1aGap_boxOk 26 ⟨114, 115, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_8 :
    ltS1aGap_boxOk 26 ⟨115, 116, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_9 :
    ltS1aGap_boxOk 26 ⟨116, 117, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_10 :
    ltS1aGap_boxOk 26 ⟨117, 118, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_11 :
    ltS1aGap_boxOk 26 ⟨118, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_12 :
    ltS1aGap_boxOk 26 ⟨119, 121, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_13 :
    ltS1aGap_boxOk 26 ⟨121, 123, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_14 :
    ltS1aGap_boxOk 26 ⟨123, 125, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_15 :
    ltS1aGap_boxOk 26 ⟨125, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_16 :
    ltS1aGap_boxOk 26 ⟨127, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_17 :
    ltS1aGap_boxOk 26 ⟨129, 131, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_18 :
    ltS1aGap_boxOk 26 ⟨131, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_19 :
    ltS1aGap_boxOk 26 ⟨133, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_20 :
    ltS1aGap_boxOk 26 ⟨135, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_21 :
    ltS1aGap_boxOk 26 ⟨137, 139, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_22 :
    ltS1aGap_boxOk 26 ⟨139, 143, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_23 :
    ltS1aGap_boxOk 26 ⟨143, 147, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_24 :
    ltS1aGap_boxOk 26 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_25 :
    ltS1aGap_boxOk 26 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_26 :
    ltS1aGap_boxOk 26 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      26 40 1 27 1 ltS1aGap_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp26_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp28_0 :
    ltS1aGap_boxOk 28 ⟨116, 117, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_1 :
    ltS1aGap_boxOk 28 ⟨117, 118, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_2 :
    ltS1aGap_boxOk 28 ⟨118, 119, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_3 :
    ltS1aGap_boxOk 28 ⟨119, 120, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_4 :
    ltS1aGap_boxOk 28 ⟨120, 121, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_5 :
    ltS1aGap_boxOk 28 ⟨121, 122, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_6 :
    ltS1aGap_boxOk 28 ⟨122, 123, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_7 :
    ltS1aGap_boxOk 28 ⟨123, 124, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_8 :
    ltS1aGap_boxOk 28 ⟨124, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_9 :
    ltS1aGap_boxOk 28 ⟨125, 127, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_10 :
    ltS1aGap_boxOk 28 ⟨127, 129, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_11 :
    ltS1aGap_boxOk 28 ⟨129, 131, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_12 :
    ltS1aGap_boxOk 28 ⟨131, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_13 :
    ltS1aGap_boxOk 28 ⟨133, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_14 :
    ltS1aGap_boxOk 28 ⟨135, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_15 :
    ltS1aGap_boxOk 28 ⟨137, 139, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_16 :
    ltS1aGap_boxOk 28 ⟨139, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_17 :
    ltS1aGap_boxOk 28 ⟨141, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_18 :
    ltS1aGap_boxOk 28 ⟨143, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_19 :
    ltS1aGap_boxOk 28 ⟨145, 149, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_20 :
    ltS1aGap_boxOk 28 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_21 :
    ltS1aGap_boxOk 28 ⟨306, 313, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_22 :
    ltS1aGap_boxOk 28 ⟨313, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      28 40 1 29 1 ltS1aGap_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp28_22 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp30_0 :
    ltS1aGap_boxOk 30 ⟨124, 125, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_1 :
    ltS1aGap_boxOk 30 ⟨125, 126, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_2 :
    ltS1aGap_boxOk 30 ⟨126, 127, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_3 :
    ltS1aGap_boxOk 30 ⟨127, 128, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_4 :
    ltS1aGap_boxOk 30 ⟨128, 129, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_5 :
    ltS1aGap_boxOk 30 ⟨129, 130, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_6 :
    ltS1aGap_boxOk 30 ⟨130, 131, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_7 :
    ltS1aGap_boxOk 30 ⟨131, 133, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_8 :
    ltS1aGap_boxOk 30 ⟨133, 135, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_9 :
    ltS1aGap_boxOk 30 ⟨135, 137, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_10 :
    ltS1aGap_boxOk 30 ⟨137, 139, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_11 :
    ltS1aGap_boxOk 30 ⟨139, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_12 :
    ltS1aGap_boxOk 30 ⟨141, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_13 :
    ltS1aGap_boxOk 30 ⟨143, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_14 :
    ltS1aGap_boxOk 30 ⟨145, 147, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_15 :
    ltS1aGap_boxOk 30 ⟨147, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_16 :
    ltS1aGap_boxOk 30 ⟨149, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_17 :
    ltS1aGap_boxOk 30 ⟨151, 155, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_18 :
    ltS1aGap_boxOk 30 ⟨310, 315, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_19 :
    ltS1aGap_boxOk 30 ⟨315, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      30 40 1 31 1 ltS1aGap_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp30_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp32_0 :
    ltS1aGap_boxOk 32 ⟨132, 133, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_1 :
    ltS1aGap_boxOk 32 ⟨133, 134, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_2 :
    ltS1aGap_boxOk 32 ⟨134, 135, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_3 :
    ltS1aGap_boxOk 32 ⟨135, 136, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_4 :
    ltS1aGap_boxOk 32 ⟨136, 137, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_5 :
    ltS1aGap_boxOk 32 ⟨137, 138, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_6 :
    ltS1aGap_boxOk 32 ⟨69, 70, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_7 :
    ltS1aGap_boxOk 32 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_8 :
    ltS1aGap_boxOk 32 ⟨71, 72, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_9 :
    ltS1aGap_boxOk 32 ⟨72, 73, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_10 :
    ltS1aGap_boxOk 32 ⟨73, 74, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_11 :
    ltS1aGap_boxOk 32 ⟨74, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_12 :
    ltS1aGap_boxOk 32 ⟨75, 76, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_13 :
    ltS1aGap_boxOk 32 ⟨76, 77, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_14 :
    ltS1aGap_boxOk 32 ⟨77, 78, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_15 :
    ltS1aGap_boxOk 32 ⟨78, 79, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_16 :
    ltS1aGap_boxOk 32 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      32 40 1 33 1 ltS1aGap_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp32_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp34_0 :
    ltS1aGap_boxOk 34 ⟨140, 141, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_1 :
    ltS1aGap_boxOk 34 ⟨141, 142, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_2 :
    ltS1aGap_boxOk 34 ⟨142, 143, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_3 :
    ltS1aGap_boxOk 34 ⟨143, 144, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_4 :
    ltS1aGap_boxOk 34 ⟨144, 145, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_5 :
    ltS1aGap_boxOk 34 ⟨145, 147, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_6 :
    ltS1aGap_boxOk 34 ⟨147, 149, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_7 :
    ltS1aGap_boxOk 34 ⟨149, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_8 :
    ltS1aGap_boxOk 34 ⟨151, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_9 :
    ltS1aGap_boxOk 34 ⟨153, 155, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_10 :
    ltS1aGap_boxOk 34 ⟨155, 157, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_11 :
    ltS1aGap_boxOk 34 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      34 40 1 35 1 ltS1aGap_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp34_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp36_0 :
    ltS1aGap_boxOk 36 ⟨296, 299, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_1 :
    ltS1aGap_boxOk 36 ⟨299, 302, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_2 :
    ltS1aGap_boxOk 36 ⟨302, 305, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_3 :
    ltS1aGap_boxOk 36 ⟨305, 308, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_4 :
    ltS1aGap_boxOk 36 ⟨308, 311, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_5 :
    ltS1aGap_boxOk 36 ⟨311, 314, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_6 :
    ltS1aGap_boxOk 36 ⟨314, 317, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_7 :
    ltS1aGap_boxOk 36 ⟨317, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      36 40 1 37 1 ltS1aGap_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp36_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp38_0 :
    ltS1aGap_boxOk 38 ⟨156, 157, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp38_1 :
    ltS1aGap_boxOk 38 ⟨157, 158, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp38_2 :
    ltS1aGap_boxOk 38 ⟨158, 159, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp38_3 :
    ltS1aGap_boxOk 38 ⟨159, 160, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      38 40 1 39 1 ltS1aGap_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp38_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1aGap_sp_all_ok :
    (List.range ltS1aGap_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
        ℓ 40 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1aGap_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1aGap_sp2_ok
  | 1 => exact ltS1aGap_sp4_ok
  | 2 => exact ltS1aGap_sp6_ok
  | 3 => exact ltS1aGap_sp8_ok
  | 4 => exact ltS1aGap_sp10_ok
  | 5 => exact ltS1aGap_sp12_ok
  | 6 => exact ltS1aGap_sp14_ok
  | 7 => exact ltS1aGap_sp16_ok
  | 8 => exact ltS1aGap_sp18_ok
  | 9 => exact ltS1aGap_sp20_ok
  | 10 => exact ltS1aGap_sp22_ok
  | 11 => exact ltS1aGap_sp24_ok
  | 12 => exact ltS1aGap_sp26_ok
  | 13 => exact ltS1aGap_sp28_ok
  | 14 => exact ltS1aGap_sp30_ok
  | 15 => exact ltS1aGap_sp32_ok
  | 16 => exact ltS1aGap_sp34_ok
  | 17 => exact ltS1aGap_sp36_ok
  | 18 => exact ltS1aGap_sp38_ok
  | _ + 19 => simp [ltS1aGap_spinSpins] at hidx

theorem ltS1aGap_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4004 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4009 : ℝ) / 8000)
    (he0 : (10897 : ℝ) / 10000 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1aGap_excluded_of_spins ltS1aGap_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
