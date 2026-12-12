/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bEven10

/-!
# Mixed Even (Final) for `[0.5165,0.517]x[1.3855,1.386]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..46]` for `m9t01u_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03b_ev28_0 :
    m9t01u_03b_evBoxOk 28 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_1 :
    m9t01u_03b_evBoxOk 28 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_2 :
    m9t01u_03b_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_3 :
    m9t01u_03b_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_4 :
    m9t01u_03b_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_5 :
    m9t01u_03b_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_6 :
    m9t01u_03b_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_7 :
    m9t01u_03b_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_8 :
    m9t01u_03b_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_9 :
    m9t01u_03b_evBoxOk 28 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_10 :
    m9t01u_03b_evBoxOk 28 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_11 :
    m9t01u_03b_evBoxOk 28 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_12 :
    m9t01u_03b_evBoxOk 28 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_13 :
    m9t01u_03b_evBoxOk 28 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_14 :
    m9t01u_03b_evBoxOk 28 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_15 :
    m9t01u_03b_evBoxOk 28 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_16 :
    m9t01u_03b_evBoxOk 28 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_17 :
    m9t01u_03b_evBoxOk 28 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_18 :
    m9t01u_03b_evBoxOk 28 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_19 :
    m9t01u_03b_evBoxOk 28 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_20 :
    m9t01u_03b_evBoxOk 28 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_21 :
    m9t01u_03b_evBoxOk 28 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_22 :
    m9t01u_03b_evBoxOk 28 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_23 :
    m9t01u_03b_evBoxOk 28 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_24 :
    m9t01u_03b_evBoxOk 28 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_25 :
    m9t01u_03b_evBoxOk 28 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      28 48 1 29 1 m9t01u_03b_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev28_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev30_0 :
    m9t01u_03b_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_1 :
    m9t01u_03b_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_2 :
    m9t01u_03b_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_3 :
    m9t01u_03b_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_4 :
    m9t01u_03b_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_5 :
    m9t01u_03b_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_6 :
    m9t01u_03b_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_7 :
    m9t01u_03b_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_8 :
    m9t01u_03b_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_9 :
    m9t01u_03b_evBoxOk 30 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_10 :
    m9t01u_03b_evBoxOk 30 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_11 :
    m9t01u_03b_evBoxOk 30 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_12 :
    m9t01u_03b_evBoxOk 30 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_13 :
    m9t01u_03b_evBoxOk 30 ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_14 :
    m9t01u_03b_evBoxOk 30 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_15 :
    m9t01u_03b_evBoxOk 30 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_16 :
    m9t01u_03b_evBoxOk 30 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_17 :
    m9t01u_03b_evBoxOk 30 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_18 :
    m9t01u_03b_evBoxOk 30 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_19 :
    m9t01u_03b_evBoxOk 30 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_20 :
    m9t01u_03b_evBoxOk 30 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_21 :
    m9t01u_03b_evBoxOk 30 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      30 48 1 31 1 m9t01u_03b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev30_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev32_0 :
    m9t01u_03b_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_1 :
    m9t01u_03b_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_2 :
    m9t01u_03b_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_3 :
    m9t01u_03b_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_4 :
    m9t01u_03b_evBoxOk 32 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_5 :
    m9t01u_03b_evBoxOk 32 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_6 :
    m9t01u_03b_evBoxOk 32 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_7 :
    m9t01u_03b_evBoxOk 32 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_8 :
    m9t01u_03b_evBoxOk 32 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_9 :
    m9t01u_03b_evBoxOk 32 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_10 :
    m9t01u_03b_evBoxOk 32 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_11 :
    m9t01u_03b_evBoxOk 32 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_12 :
    m9t01u_03b_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_13 :
    m9t01u_03b_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_14 :
    m9t01u_03b_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_15 :
    m9t01u_03b_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_16 :
    m9t01u_03b_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_17 :
    m9t01u_03b_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      32 48 1 33 1 m9t01u_03b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev32_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev34_0 :
    m9t01u_03b_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_1 :
    m9t01u_03b_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_2 :
    m9t01u_03b_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_3 :
    m9t01u_03b_evBoxOk 34 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_4 :
    m9t01u_03b_evBoxOk 34 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_5 :
    m9t01u_03b_evBoxOk 34 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_6 :
    m9t01u_03b_evBoxOk 34 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_7 :
    m9t01u_03b_evBoxOk 34 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_8 :
    m9t01u_03b_evBoxOk 34 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_9 :
    m9t01u_03b_evBoxOk 34 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_10 :
    m9t01u_03b_evBoxOk 34 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_11 :
    m9t01u_03b_evBoxOk 34 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_12 :
    m9t01u_03b_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_13 :
    m9t01u_03b_evBoxOk 34 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_14 :
    m9t01u_03b_evBoxOk 34 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      34 48 1 35 1 m9t01u_03b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev34_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev36_0 :
    m9t01u_03b_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_1 :
    m9t01u_03b_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_2 :
    m9t01u_03b_evBoxOk 36 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_3 :
    m9t01u_03b_evBoxOk 36 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_4 :
    m9t01u_03b_evBoxOk 36 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_5 :
    m9t01u_03b_evBoxOk 36 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_6 :
    m9t01u_03b_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_7 :
    m9t01u_03b_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_8 :
    m9t01u_03b_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_9 :
    m9t01u_03b_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_10 :
    m9t01u_03b_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_11 :
    m9t01u_03b_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      36 48 1 37 1 m9t01u_03b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev38_0 :
    m9t01u_03b_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_1 :
    m9t01u_03b_evBoxOk 38 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_2 :
    m9t01u_03b_evBoxOk 38 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_3 :
    m9t01u_03b_evBoxOk 38 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_4 :
    m9t01u_03b_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_5 :
    m9t01u_03b_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_6 :
    m9t01u_03b_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_7 :
    m9t01u_03b_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_8 :
    m9t01u_03b_evBoxOk 38 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_9 :
    m9t01u_03b_evBoxOk 38 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      38 48 1 39 1 m9t01u_03b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev40_0 :
    m9t01u_03b_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_1 :
    m9t01u_03b_evBoxOk 40 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_2 :
    m9t01u_03b_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_3 :
    m9t01u_03b_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_4 :
    m9t01u_03b_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_5 :
    m9t01u_03b_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_6 :
    m9t01u_03b_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_7 :
    m9t01u_03b_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      40 48 1 41 1 m9t01u_03b_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev42_0 :
    m9t01u_03b_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev42_1 :
    m9t01u_03b_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev42_2 :
    m9t01u_03b_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev42_3 :
    m9t01u_03b_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev42_4 :
    m9t01u_03b_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      42 48 1 43 1 m9t01u_03b_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev44_0 :
    m9t01u_03b_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev44_1 :
    m9t01u_03b_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev44_2 :
    m9t01u_03b_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      44 48 1 45 1 m9t01u_03b_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03b_ev46_0 :
    m9t01u_03b_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      46 48 1 47 1 m9t01u_03b_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9t01u_03b_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      1033 1034 2771 2772 2000
      48 1 m9t01u_03b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9t01u_03b_ev0_ok
  | 1 => exact m9t01u_03b_ev2_ok
  | 2 => exact m9t01u_03b_ev4_ok
  | 3 => exact m9t01u_03b_ev6_ok
  | 4 => exact m9t01u_03b_ev8_ok
  | 5 => exact m9t01u_03b_ev10_ok
  | 6 => exact m9t01u_03b_ev12_ok
  | 7 => exact m9t01u_03b_ev14_ok
  | 8 => exact m9t01u_03b_ev16_ok
  | 9 => exact m9t01u_03b_ev18_ok
  | 10 => exact m9t01u_03b_ev20_ok
  | 11 => exact m9t01u_03b_ev22_ok
  | 12 => exact m9t01u_03b_ev24_ok
  | 13 => exact m9t01u_03b_ev26_ok
  | 14 => exact m9t01u_03b_ev28_ok
  | 15 => exact m9t01u_03b_ev30_ok
  | 16 => exact m9t01u_03b_ev32_ok
  | 17 => exact m9t01u_03b_ev34_ok
  | 18 => exact m9t01u_03b_ev36_ok
  | 19 => exact m9t01u_03b_ev38_ok
  | 20 => exact m9t01u_03b_ev40_ok
  | 21 => exact m9t01u_03b_ev42_ok
  | 22 => exact m9t01u_03b_ev44_ok
  | 23 => exact m9t01u_03b_ev46_ok
  | _ + 24 => simp [m9t01u_03b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
