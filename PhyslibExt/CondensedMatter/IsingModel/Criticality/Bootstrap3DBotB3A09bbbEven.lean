/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven7

/-!
# Mixed Even (Final) for `[0.5177,0.5184]x[1.2585,1.26]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..46]` for `b3a_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbb_ev22_0 :
    b3a_09bbb_evBoxOk 22 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_1 :
    b3a_09bbb_evBoxOk 22 ⟨47, 49, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_2 :
    b3a_09bbb_evBoxOk 22 ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_3 :
    b3a_09bbb_evBoxOk 22 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_4 :
    b3a_09bbb_evBoxOk 22 ⟨53, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_5 :
    b3a_09bbb_evBoxOk 22 ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_6 :
    b3a_09bbb_evBoxOk 22 ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_7 :
    b3a_09bbb_evBoxOk 22 ⟨59, 61, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_8 :
    b3a_09bbb_evBoxOk 22 ⟨61, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_9 :
    b3a_09bbb_evBoxOk 22 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_10 :
    b3a_09bbb_evBoxOk 22 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_11 :
    b3a_09bbb_evBoxOk 22 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_12 :
    b3a_09bbb_evBoxOk 22 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_13 :
    b3a_09bbb_evBoxOk 22 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_14 :
    b3a_09bbb_evBoxOk 22 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_15 :
    b3a_09bbb_evBoxOk 22 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_16 :
    b3a_09bbb_evBoxOk 22 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_17 :
    b3a_09bbb_evBoxOk 22 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_18 :
    b3a_09bbb_evBoxOk 22 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_19 :
    b3a_09bbb_evBoxOk 22 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_20 :
    b3a_09bbb_evBoxOk 22 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_21 :
    b3a_09bbb_evBoxOk 22 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_22 :
    b3a_09bbb_evBoxOk 22 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_23 :
    b3a_09bbb_evBoxOk 22 ⟨91, 95, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_24 :
    b3a_09bbb_evBoxOk 22 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      22 48 1 23 1 b3a_09bbb_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev22_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev24_0 :
    b3a_09bbb_evBoxOk 24 ⟨25, 26, 1, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_1 :
    b3a_09bbb_evBoxOk 24 ⟨26, 27, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_2 :
    b3a_09bbb_evBoxOk 24 ⟨27, 28, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_3 :
    b3a_09bbb_evBoxOk 24 ⟨28, 29, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_4 :
    b3a_09bbb_evBoxOk 24 ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_5 :
    b3a_09bbb_evBoxOk 24 ⟨30, 31, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_6 :
    b3a_09bbb_evBoxOk 24 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_7 :
    b3a_09bbb_evBoxOk 24 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_8 :
    b3a_09bbb_evBoxOk 24 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_9 :
    b3a_09bbb_evBoxOk 24 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_10 :
    b3a_09bbb_evBoxOk 24 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_11 :
    b3a_09bbb_evBoxOk 24 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_12 :
    b3a_09bbb_evBoxOk 24 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_13 :
    b3a_09bbb_evBoxOk 24 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_14 :
    b3a_09bbb_evBoxOk 24 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_15 :
    b3a_09bbb_evBoxOk 24 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_16 :
    b3a_09bbb_evBoxOk 24 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_17 :
    b3a_09bbb_evBoxOk 24 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_18 :
    b3a_09bbb_evBoxOk 24 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_19 :
    b3a_09bbb_evBoxOk 24 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_20 :
    b3a_09bbb_evBoxOk 24 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_21 :
    b3a_09bbb_evBoxOk 24 ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      24 48 1 25 1 b3a_09bbb_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev24_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev26_0 :
    b3a_09bbb_evBoxOk 26 ⟨27, 28, 1, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_1 :
    b3a_09bbb_evBoxOk 26 ⟨28, 29, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_2 :
    b3a_09bbb_evBoxOk 26 ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_3 :
    b3a_09bbb_evBoxOk 26 ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_4 :
    b3a_09bbb_evBoxOk 26 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_5 :
    b3a_09bbb_evBoxOk 26 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_6 :
    b3a_09bbb_evBoxOk 26 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_7 :
    b3a_09bbb_evBoxOk 26 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_8 :
    b3a_09bbb_evBoxOk 26 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_9 :
    b3a_09bbb_evBoxOk 26 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_10 :
    b3a_09bbb_evBoxOk 26 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_11 :
    b3a_09bbb_evBoxOk 26 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_12 :
    b3a_09bbb_evBoxOk 26 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_13 :
    b3a_09bbb_evBoxOk 26 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_14 :
    b3a_09bbb_evBoxOk 26 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_15 :
    b3a_09bbb_evBoxOk 26 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_16 :
    b3a_09bbb_evBoxOk 26 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_17 :
    b3a_09bbb_evBoxOk 26 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_18 :
    b3a_09bbb_evBoxOk 26 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_19 :
    b3a_09bbb_evBoxOk 26 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_20 :
    b3a_09bbb_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      26 48 1 27 1 b3a_09bbb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev26_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev28_0 :
    b3a_09bbb_evBoxOk 28 ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_1 :
    b3a_09bbb_evBoxOk 28 ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_2 :
    b3a_09bbb_evBoxOk 28 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_3 :
    b3a_09bbb_evBoxOk 28 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_4 :
    b3a_09bbb_evBoxOk 28 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_5 :
    b3a_09bbb_evBoxOk 28 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_6 :
    b3a_09bbb_evBoxOk 28 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_7 :
    b3a_09bbb_evBoxOk 28 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_8 :
    b3a_09bbb_evBoxOk 28 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_9 :
    b3a_09bbb_evBoxOk 28 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_10 :
    b3a_09bbb_evBoxOk 28 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_11 :
    b3a_09bbb_evBoxOk 28 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_12 :
    b3a_09bbb_evBoxOk 28 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_13 :
    b3a_09bbb_evBoxOk 28 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_14 :
    b3a_09bbb_evBoxOk 28 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_15 :
    b3a_09bbb_evBoxOk 28 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_16 :
    b3a_09bbb_evBoxOk 28 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_17 :
    b3a_09bbb_evBoxOk 28 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_18 :
    b3a_09bbb_evBoxOk 28 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      28 48 1 29 1 b3a_09bbb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev28_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev30_0 :
    b3a_09bbb_evBoxOk 30 ⟨31, 32, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_1 :
    b3a_09bbb_evBoxOk 30 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_2 :
    b3a_09bbb_evBoxOk 30 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_3 :
    b3a_09bbb_evBoxOk 30 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_4 :
    b3a_09bbb_evBoxOk 30 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_5 :
    b3a_09bbb_evBoxOk 30 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_6 :
    b3a_09bbb_evBoxOk 30 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_7 :
    b3a_09bbb_evBoxOk 30 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_8 :
    b3a_09bbb_evBoxOk 30 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_9 :
    b3a_09bbb_evBoxOk 30 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_10 :
    b3a_09bbb_evBoxOk 30 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_11 :
    b3a_09bbb_evBoxOk 30 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_12 :
    b3a_09bbb_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_13 :
    b3a_09bbb_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_14 :
    b3a_09bbb_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_15 :
    b3a_09bbb_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_16 :
    b3a_09bbb_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      30 48 1 31 1 b3a_09bbb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev30_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev32_0 :
    b3a_09bbb_evBoxOk 32 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_1 :
    b3a_09bbb_evBoxOk 32 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_2 :
    b3a_09bbb_evBoxOk 32 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_3 :
    b3a_09bbb_evBoxOk 32 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_4 :
    b3a_09bbb_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_5 :
    b3a_09bbb_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_6 :
    b3a_09bbb_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_7 :
    b3a_09bbb_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_8 :
    b3a_09bbb_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_9 :
    b3a_09bbb_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_10 :
    b3a_09bbb_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_11 :
    b3a_09bbb_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_12 :
    b3a_09bbb_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_13 :
    b3a_09bbb_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_14 :
    b3a_09bbb_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      32 48 1 33 1 b3a_09bbb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev32_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev34_0 :
    b3a_09bbb_evBoxOk 34 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_1 :
    b3a_09bbb_evBoxOk 34 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_2 :
    b3a_09bbb_evBoxOk 34 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_3 :
    b3a_09bbb_evBoxOk 34 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_4 :
    b3a_09bbb_evBoxOk 34 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_5 :
    b3a_09bbb_evBoxOk 34 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_6 :
    b3a_09bbb_evBoxOk 34 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_7 :
    b3a_09bbb_evBoxOk 34 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_8 :
    b3a_09bbb_evBoxOk 34 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_9 :
    b3a_09bbb_evBoxOk 34 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_10 :
    b3a_09bbb_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_11 :
    b3a_09bbb_evBoxOk 34 ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      34 48 1 35 1 b3a_09bbb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev34_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev36_0 :
    b3a_09bbb_evBoxOk 36 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_1 :
    b3a_09bbb_evBoxOk 36 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_2 :
    b3a_09bbb_evBoxOk 36 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_3 :
    b3a_09bbb_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_4 :
    b3a_09bbb_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_5 :
    b3a_09bbb_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_6 :
    b3a_09bbb_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_7 :
    b3a_09bbb_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_8 :
    b3a_09bbb_evBoxOk 36 ⟨45, 47, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_9 :
    b3a_09bbb_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      36 48 1 37 1 b3a_09bbb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev36_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev38_0 :
    b3a_09bbb_evBoxOk 38 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_1 :
    b3a_09bbb_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_2 :
    b3a_09bbb_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_3 :
    b3a_09bbb_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_4 :
    b3a_09bbb_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_5 :
    b3a_09bbb_evBoxOk 38 ⟨44, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_6 :
    b3a_09bbb_evBoxOk 38 ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      38 48 1 39 1 b3a_09bbb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev38_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev40_0 :
    b3a_09bbb_evBoxOk 40 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev40_1 :
    b3a_09bbb_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev40_2 :
    b3a_09bbb_evBoxOk 40 ⟨43, 45, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev40_3 :
    b3a_09bbb_evBoxOk 40 ⟨90, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev40_4 :
    b3a_09bbb_evBoxOk 40 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      40 48 1 41 1 b3a_09bbb_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev40_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev42_0 :
    b3a_09bbb_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev42_1 :
    b3a_09bbb_evBoxOk 42 ⟨44, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev42_2 :
    b3a_09bbb_evBoxOk 42 ⟨46, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      42 48 1 43 1 b3a_09bbb_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev42_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev44_0 :
    b3a_09bbb_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev44_1 :
    b3a_09bbb_evBoxOk 44 ⟨46, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      44 48 1 45 1 b3a_09bbb_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev44_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_ev46_0 :
    b3a_09bbb_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      b3a_09bbb_hsI b3a_09bbb_hσI b3a_09bbb_heI
      46 48 1 47 1 b3a_09bbb_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b3a_09bbb_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_m11 b3a_09bbb_m12 b3a_09bbb_m22
      b3a_09bbb_m11Col b3a_09bbb_m12Col b3a_09bbb_m22Col
      5177 5184 12585 12600 10000
      48 1 b3a_09bbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b3a_09bbb_ev0_ok
  | 1 => exact b3a_09bbb_ev2_ok
  | 2 => exact b3a_09bbb_ev4_ok
  | 3 => exact b3a_09bbb_ev6_ok
  | 4 => exact b3a_09bbb_ev8_ok
  | 5 => exact b3a_09bbb_ev10_ok
  | 6 => exact b3a_09bbb_ev12_ok
  | 7 => exact b3a_09bbb_ev14_ok
  | 8 => exact b3a_09bbb_ev16_ok
  | 9 => exact b3a_09bbb_ev18_ok
  | 10 => exact b3a_09bbb_ev20_ok
  | 11 => exact b3a_09bbb_ev22_ok
  | 12 => exact b3a_09bbb_ev24_ok
  | 13 => exact b3a_09bbb_ev26_ok
  | 14 => exact b3a_09bbb_ev28_ok
  | 15 => exact b3a_09bbb_ev30_ok
  | 16 => exact b3a_09bbb_ev32_ok
  | 17 => exact b3a_09bbb_ev34_ok
  | 18 => exact b3a_09bbb_ev36_ok
  | 19 => exact b3a_09bbb_ev38_ok
  | 20 => exact b3a_09bbb_ev40_ok
  | 21 => exact b3a_09bbb_ev42_ok
  | 22 => exact b3a_09bbb_ev44_ok
  | 23 => exact b3a_09bbb_ev46_ok
  | _ + 24 => simp [b3a_09bbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
