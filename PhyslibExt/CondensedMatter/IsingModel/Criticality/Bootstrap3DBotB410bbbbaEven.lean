/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaEven13

/-!
# Mixed Even (Final) for `[0.51805,0.5184]x[1.37375,1.374375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..46]` for `b4_10bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbba_ev32_0 :
    b4_10bbbba_evBoxOk 32 ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_1 :
    b4_10bbbba_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_2 :
    b4_10bbbba_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_3 :
    b4_10bbbba_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_4 :
    b4_10bbbba_evBoxOk 32 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_5 :
    b4_10bbbba_evBoxOk 32 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_6 :
    b4_10bbbba_evBoxOk 32 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_7 :
    b4_10bbbba_evBoxOk 32 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_8 :
    b4_10bbbba_evBoxOk 32 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_9 :
    b4_10bbbba_evBoxOk 32 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_10 :
    b4_10bbbba_evBoxOk 32 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_11 :
    b4_10bbbba_evBoxOk 32 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_12 :
    b4_10bbbba_evBoxOk 32 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_13 :
    b4_10bbbba_evBoxOk 32 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_14 :
    b4_10bbbba_evBoxOk 32 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_15 :
    b4_10bbbba_evBoxOk 32 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_16 :
    b4_10bbbba_evBoxOk 32 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_17 :
    b4_10bbbba_evBoxOk 32 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_18 :
    b4_10bbbba_evBoxOk 32 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_19 :
    b4_10bbbba_evBoxOk 32 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_20 :
    b4_10bbbba_evBoxOk 32 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_21 :
    b4_10bbbba_evBoxOk 32 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_22 :
    b4_10bbbba_evBoxOk 32 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_23 :
    b4_10bbbba_evBoxOk 32 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_24 :
    b4_10bbbba_evBoxOk 32 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_25 :
    b4_10bbbba_evBoxOk 32 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_26 :
    b4_10bbbba_evBoxOk 32 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_27 :
    b4_10bbbba_evBoxOk 32 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_28 :
    b4_10bbbba_evBoxOk 32 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_29 :
    b4_10bbbba_evBoxOk 32 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      32 48 1 33 1 b4_10bbbba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev32_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev34_0 :
    b4_10bbbba_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_1 :
    b4_10bbbba_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_2 :
    b4_10bbbba_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_3 :
    b4_10bbbba_evBoxOk 34 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_4 :
    b4_10bbbba_evBoxOk 34 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_5 :
    b4_10bbbba_evBoxOk 34 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_6 :
    b4_10bbbba_evBoxOk 34 ⟨38, 39, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_7 :
    b4_10bbbba_evBoxOk 34 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_8 :
    b4_10bbbba_evBoxOk 34 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_9 :
    b4_10bbbba_evBoxOk 34 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_10 :
    b4_10bbbba_evBoxOk 34 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_11 :
    b4_10bbbba_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_12 :
    b4_10bbbba_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_13 :
    b4_10bbbba_evBoxOk 34 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_14 :
    b4_10bbbba_evBoxOk 34 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_15 :
    b4_10bbbba_evBoxOk 34 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      34 48 1 35 1 b4_10bbbba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev34_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev36_0 :
    b4_10bbbba_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_1 :
    b4_10bbbba_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_2 :
    b4_10bbbba_evBoxOk 36 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_3 :
    b4_10bbbba_evBoxOk 36 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_4 :
    b4_10bbbba_evBoxOk 36 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_5 :
    b4_10bbbba_evBoxOk 36 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_6 :
    b4_10bbbba_evBoxOk 36 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_7 :
    b4_10bbbba_evBoxOk 36 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_8 :
    b4_10bbbba_evBoxOk 36 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_9 :
    b4_10bbbba_evBoxOk 36 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_10 :
    b4_10bbbba_evBoxOk 36 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_11 :
    b4_10bbbba_evBoxOk 36 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_12 :
    b4_10bbbba_evBoxOk 36 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      36 48 1 37 1 b4_10bbbba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev36_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev38_0 :
    b4_10bbbba_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_1 :
    b4_10bbbba_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_2 :
    b4_10bbbba_evBoxOk 38 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_3 :
    b4_10bbbba_evBoxOk 38 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_4 :
    b4_10bbbba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_5 :
    b4_10bbbba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_6 :
    b4_10bbbba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_7 :
    b4_10bbbba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_8 :
    b4_10bbbba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_9 :
    b4_10bbbba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      38 48 1 39 1 b4_10bbbba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev40_0 :
    b4_10bbbba_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_1 :
    b4_10bbbba_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_2 :
    b4_10bbbba_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_3 :
    b4_10bbbba_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_4 :
    b4_10bbbba_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_5 :
    b4_10bbbba_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_6 :
    b4_10bbbba_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_7 :
    b4_10bbbba_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      40 48 1 41 1 b4_10bbbba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev42_0 :
    b4_10bbbba_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_1 :
    b4_10bbbba_evBoxOk 42 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_2 :
    b4_10bbbba_evBoxOk 42 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_3 :
    b4_10bbbba_evBoxOk 42 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_4 :
    b4_10bbbba_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_5 :
    b4_10bbbba_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      42 48 1 43 1 b4_10bbbba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev44_0 :
    b4_10bbbba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev44_1 :
    b4_10bbbba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev44_2 :
    b4_10bbbba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      44 48 1 45 1 b4_10bbbba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_10bbbba_ev46_0 :
    b4_10bbbba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      46 48 1 47 1 b4_10bbbba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b4_10bbbba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      20722 20736 54950 54975 40000
      48 1 b4_10bbbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b4_10bbbba_ev0_ok
  | 1 => exact b4_10bbbba_ev2_ok
  | 2 => exact b4_10bbbba_ev4_ok
  | 3 => exact b4_10bbbba_ev6_ok
  | 4 => exact b4_10bbbba_ev8_ok
  | 5 => exact b4_10bbbba_ev10_ok
  | 6 => exact b4_10bbbba_ev12_ok
  | 7 => exact b4_10bbbba_ev14_ok
  | 8 => exact b4_10bbbba_ev16_ok
  | 9 => exact b4_10bbbba_ev18_ok
  | 10 => exact b4_10bbbba_ev20_ok
  | 11 => exact b4_10bbbba_ev22_ok
  | 12 => exact b4_10bbbba_ev24_ok
  | 13 => exact b4_10bbbba_ev26_ok
  | 14 => exact b4_10bbbba_ev28_ok
  | 15 => exact b4_10bbbba_ev30_ok
  | 16 => exact b4_10bbbba_ev32_ok
  | 17 => exact b4_10bbbba_ev34_ok
  | 18 => exact b4_10bbbba_ev36_ok
  | 19 => exact b4_10bbbba_ev38_ok
  | 20 => exact b4_10bbbba_ev40_ok
  | 21 => exact b4_10bbbba_ev42_ok
  | 22 => exact b4_10bbbba_ev44_ok
  | 23 => exact b4_10bbbba_ev46_ok
  | _ + 24 => simp [b4_10bbbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
