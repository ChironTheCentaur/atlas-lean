/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven9

/-!
# Mixed Even (Final) for `[0.51805,0.518225]x[1.396,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..46]` for `b6q1_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03ba_ev24_0 :
    b6q1_03ba_evBoxOk 24 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_1 :
    b6q1_03ba_evBoxOk 24 ⟨51, 52, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_2 :
    b6q1_03ba_evBoxOk 24 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_3 :
    b6q1_03ba_evBoxOk 24 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_4 :
    b6q1_03ba_evBoxOk 24 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_5 :
    b6q1_03ba_evBoxOk 24 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_6 :
    b6q1_03ba_evBoxOk 24 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_7 :
    b6q1_03ba_evBoxOk 24 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_8 :
    b6q1_03ba_evBoxOk 24 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_9 :
    b6q1_03ba_evBoxOk 24 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_10 :
    b6q1_03ba_evBoxOk 24 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_11 :
    b6q1_03ba_evBoxOk 24 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_12 :
    b6q1_03ba_evBoxOk 24 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_13 :
    b6q1_03ba_evBoxOk 24 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_14 :
    b6q1_03ba_evBoxOk 24 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_15 :
    b6q1_03ba_evBoxOk 24 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_16 :
    b6q1_03ba_evBoxOk 24 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_17 :
    b6q1_03ba_evBoxOk 24 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_18 :
    b6q1_03ba_evBoxOk 24 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_19 :
    b6q1_03ba_evBoxOk 24 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_20 :
    b6q1_03ba_evBoxOk 24 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_21 :
    b6q1_03ba_evBoxOk 24 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_22 :
    b6q1_03ba_evBoxOk 24 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_23 :
    b6q1_03ba_evBoxOk 24 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_24 :
    b6q1_03ba_evBoxOk 24 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_25 :
    b6q1_03ba_evBoxOk 24 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_26 :
    b6q1_03ba_evBoxOk 24 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_27 :
    b6q1_03ba_evBoxOk 24 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_28 :
    b6q1_03ba_evBoxOk 24 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_29 :
    b6q1_03ba_evBoxOk 24 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_30 :
    b6q1_03ba_evBoxOk 24 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_31 :
    b6q1_03ba_evBoxOk 24 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_32 :
    b6q1_03ba_evBoxOk 24 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_33 :
    b6q1_03ba_evBoxOk 24 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_34 :
    b6q1_03ba_evBoxOk 24 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_35 :
    b6q1_03ba_evBoxOk 24 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_36 :
    b6q1_03ba_evBoxOk 24 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_37 :
    b6q1_03ba_evBoxOk 24 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_38 :
    b6q1_03ba_evBoxOk 24 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_39 :
    b6q1_03ba_evBoxOk 24 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      24 48 1 25 1 b6q1_03ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev24_39 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev26_0 :
    b6q1_03ba_evBoxOk 26 ⟨54, 55, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_1 :
    b6q1_03ba_evBoxOk 26 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_2 :
    b6q1_03ba_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_3 :
    b6q1_03ba_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_4 :
    b6q1_03ba_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_5 :
    b6q1_03ba_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_6 :
    b6q1_03ba_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_7 :
    b6q1_03ba_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_8 :
    b6q1_03ba_evBoxOk 26 ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_9 :
    b6q1_03ba_evBoxOk 26 ⟨32, 33, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_10 :
    b6q1_03ba_evBoxOk 26 ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_11 :
    b6q1_03ba_evBoxOk 26 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_12 :
    b6q1_03ba_evBoxOk 26 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_13 :
    b6q1_03ba_evBoxOk 26 ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_14 :
    b6q1_03ba_evBoxOk 26 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_15 :
    b6q1_03ba_evBoxOk 26 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_16 :
    b6q1_03ba_evBoxOk 26 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_17 :
    b6q1_03ba_evBoxOk 26 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_18 :
    b6q1_03ba_evBoxOk 26 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_19 :
    b6q1_03ba_evBoxOk 26 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_20 :
    b6q1_03ba_evBoxOk 26 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_21 :
    b6q1_03ba_evBoxOk 26 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_22 :
    b6q1_03ba_evBoxOk 26 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_23 :
    b6q1_03ba_evBoxOk 26 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_24 :
    b6q1_03ba_evBoxOk 26 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      26 48 1 27 1 b6q1_03ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev26_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev28_0 :
    b6q1_03ba_evBoxOk 28 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_1 :
    b6q1_03ba_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_2 :
    b6q1_03ba_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_3 :
    b6q1_03ba_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_4 :
    b6q1_03ba_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_5 :
    b6q1_03ba_evBoxOk 28 ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_6 :
    b6q1_03ba_evBoxOk 28 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_7 :
    b6q1_03ba_evBoxOk 28 ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_8 :
    b6q1_03ba_evBoxOk 28 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_9 :
    b6q1_03ba_evBoxOk 28 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_10 :
    b6q1_03ba_evBoxOk 28 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_11 :
    b6q1_03ba_evBoxOk 28 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_12 :
    b6q1_03ba_evBoxOk 28 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_13 :
    b6q1_03ba_evBoxOk 28 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_14 :
    b6q1_03ba_evBoxOk 28 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_15 :
    b6q1_03ba_evBoxOk 28 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_16 :
    b6q1_03ba_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_17 :
    b6q1_03ba_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_18 :
    b6q1_03ba_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_19 :
    b6q1_03ba_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_20 :
    b6q1_03ba_evBoxOk 28 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_21 :
    b6q1_03ba_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      28 48 1 29 1 b6q1_03ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev28_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev30_0 :
    b6q1_03ba_evBoxOk 30 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_1 :
    b6q1_03ba_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_2 :
    b6q1_03ba_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_3 :
    b6q1_03ba_evBoxOk 30 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_4 :
    b6q1_03ba_evBoxOk 30 ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_5 :
    b6q1_03ba_evBoxOk 30 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_6 :
    b6q1_03ba_evBoxOk 30 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_7 :
    b6q1_03ba_evBoxOk 30 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_8 :
    b6q1_03ba_evBoxOk 30 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_9 :
    b6q1_03ba_evBoxOk 30 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_10 :
    b6q1_03ba_evBoxOk 30 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_11 :
    b6q1_03ba_evBoxOk 30 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_12 :
    b6q1_03ba_evBoxOk 30 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_13 :
    b6q1_03ba_evBoxOk 30 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_14 :
    b6q1_03ba_evBoxOk 30 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_15 :
    b6q1_03ba_evBoxOk 30 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_16 :
    b6q1_03ba_evBoxOk 30 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_17 :
    b6q1_03ba_evBoxOk 30 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_18 :
    b6q1_03ba_evBoxOk 30 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      30 48 1 31 1 b6q1_03ba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev30_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev32_0 :
    b6q1_03ba_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_1 :
    b6q1_03ba_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_2 :
    b6q1_03ba_evBoxOk 32 ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_3 :
    b6q1_03ba_evBoxOk 32 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_4 :
    b6q1_03ba_evBoxOk 32 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_5 :
    b6q1_03ba_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_6 :
    b6q1_03ba_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_7 :
    b6q1_03ba_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_8 :
    b6q1_03ba_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_9 :
    b6q1_03ba_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_10 :
    b6q1_03ba_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_11 :
    b6q1_03ba_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_12 :
    b6q1_03ba_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_13 :
    b6q1_03ba_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_14 :
    b6q1_03ba_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_15 :
    b6q1_03ba_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      32 48 1 33 1 b6q1_03ba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev32_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev34_0 :
    b6q1_03ba_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_1 :
    b6q1_03ba_evBoxOk 34 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_2 :
    b6q1_03ba_evBoxOk 34 ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_3 :
    b6q1_03ba_evBoxOk 34 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_4 :
    b6q1_03ba_evBoxOk 34 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_5 :
    b6q1_03ba_evBoxOk 34 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_6 :
    b6q1_03ba_evBoxOk 34 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_7 :
    b6q1_03ba_evBoxOk 34 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_8 :
    b6q1_03ba_evBoxOk 34 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_9 :
    b6q1_03ba_evBoxOk 34 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_10 :
    b6q1_03ba_evBoxOk 34 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_11 :
    b6q1_03ba_evBoxOk 34 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_12 :
    b6q1_03ba_evBoxOk 34 ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      34 48 1 35 1 b6q1_03ba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev34_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev36_0 :
    b6q1_03ba_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_1 :
    b6q1_03ba_evBoxOk 36 ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_2 :
    b6q1_03ba_evBoxOk 36 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_3 :
    b6q1_03ba_evBoxOk 36 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_4 :
    b6q1_03ba_evBoxOk 36 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_5 :
    b6q1_03ba_evBoxOk 36 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_6 :
    b6q1_03ba_evBoxOk 36 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_7 :
    b6q1_03ba_evBoxOk 36 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_8 :
    b6q1_03ba_evBoxOk 36 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_9 :
    b6q1_03ba_evBoxOk 36 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_10 :
    b6q1_03ba_evBoxOk 36 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      36 48 1 37 1 b6q1_03ba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev38_0 :
    b6q1_03ba_evBoxOk 38 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_1 :
    b6q1_03ba_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_2 :
    b6q1_03ba_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_3 :
    b6q1_03ba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_4 :
    b6q1_03ba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_5 :
    b6q1_03ba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_6 :
    b6q1_03ba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_7 :
    b6q1_03ba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_8 :
    b6q1_03ba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      38 48 1 39 1 b6q1_03ba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev40_0 :
    b6q1_03ba_evBoxOk 40 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_1 :
    b6q1_03ba_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_2 :
    b6q1_03ba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_3 :
    b6q1_03ba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_4 :
    b6q1_03ba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_5 :
    b6q1_03ba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_6 :
    b6q1_03ba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      40 48 1 41 1 b6q1_03ba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev42_0 :
    b6q1_03ba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev42_1 :
    b6q1_03ba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev42_2 :
    b6q1_03ba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev42_3 :
    b6q1_03ba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev42_4 :
    b6q1_03ba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      42 48 1 43 1 b6q1_03ba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev44_0 :
    b6q1_03ba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev44_1 :
    b6q1_03ba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev44_2 :
    b6q1_03ba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      44 48 1 45 1 b6q1_03ba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_ev46_0 :
    b6q1_03ba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      b6q1_03ba_hsI b6q1_03ba_hσI b6q1_03ba_heI
      46 48 1 47 1 b6q1_03ba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b6q1_03ba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_m11 b6q1_03ba_m12 b6q1_03ba_m22
      b6q1_03ba_m11Col b6q1_03ba_m12Col b6q1_03ba_m22Col
      20722 20729 55840 55860 40000
      48 1 b6q1_03ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b6q1_03ba_ev0_ok
  | 1 => exact b6q1_03ba_ev2_ok
  | 2 => exact b6q1_03ba_ev4_ok
  | 3 => exact b6q1_03ba_ev6_ok
  | 4 => exact b6q1_03ba_ev8_ok
  | 5 => exact b6q1_03ba_ev10_ok
  | 6 => exact b6q1_03ba_ev12_ok
  | 7 => exact b6q1_03ba_ev14_ok
  | 8 => exact b6q1_03ba_ev16_ok
  | 9 => exact b6q1_03ba_ev18_ok
  | 10 => exact b6q1_03ba_ev20_ok
  | 11 => exact b6q1_03ba_ev22_ok
  | 12 => exact b6q1_03ba_ev24_ok
  | 13 => exact b6q1_03ba_ev26_ok
  | 14 => exact b6q1_03ba_ev28_ok
  | 15 => exact b6q1_03ba_ev30_ok
  | 16 => exact b6q1_03ba_ev32_ok
  | 17 => exact b6q1_03ba_ev34_ok
  | 18 => exact b6q1_03ba_ev36_ok
  | 19 => exact b6q1_03ba_ev38_ok
  | 20 => exact b6q1_03ba_ev40_ok
  | 21 => exact b6q1_03ba_ev42_ok
  | 22 => exact b6q1_03ba_ev44_ok
  | 23 => exact b6q1_03ba_ev46_ok
  | _ + 24 => simp [b6q1_03ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
