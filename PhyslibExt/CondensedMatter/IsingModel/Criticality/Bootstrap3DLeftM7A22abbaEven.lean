/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22abbaEven10

/-!
# Mixed Even (Final) for `[0.51425,0.514625]x[1.22125,1.2225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..46]` for `m7a_22abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_22abba_ev24_0 :
    m7a_22abba_evBoxOk 24 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_1 :
    m7a_22abba_evBoxOk 24 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_2 :
    m7a_22abba_evBoxOk 24 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_3 :
    m7a_22abba_evBoxOk 24 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_4 :
    m7a_22abba_evBoxOk 24 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_5 :
    m7a_22abba_evBoxOk 24 ⟨55, 57, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_6 :
    m7a_22abba_evBoxOk 24 ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_7 :
    m7a_22abba_evBoxOk 24 ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_8 :
    m7a_22abba_evBoxOk 24 ⟨61, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_9 :
    m7a_22abba_evBoxOk 24 ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_10 :
    m7a_22abba_evBoxOk 24 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_11 :
    m7a_22abba_evBoxOk 24 ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_12 :
    m7a_22abba_evBoxOk 24 ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_13 :
    m7a_22abba_evBoxOk 24 ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_14 :
    m7a_22abba_evBoxOk 24 ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_15 :
    m7a_22abba_evBoxOk 24 ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_16 :
    m7a_22abba_evBoxOk 24 ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_17 :
    m7a_22abba_evBoxOk 24 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_18 :
    m7a_22abba_evBoxOk 24 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_19 :
    m7a_22abba_evBoxOk 24 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_20 :
    m7a_22abba_evBoxOk 24 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_21 :
    m7a_22abba_evBoxOk 24 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_22 :
    m7a_22abba_evBoxOk 24 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_23 :
    m7a_22abba_evBoxOk 24 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_24 :
    m7a_22abba_evBoxOk 24 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_25 :
    m7a_22abba_evBoxOk 24 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      24 48 1 25 1 m7a_22abba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev24_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev26_0 :
    m7a_22abba_evBoxOk 26 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_1 :
    m7a_22abba_evBoxOk 26 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_2 :
    m7a_22abba_evBoxOk 26 ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_3 :
    m7a_22abba_evBoxOk 26 ⟨29, 30, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_4 :
    m7a_22abba_evBoxOk 26 ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_5 :
    m7a_22abba_evBoxOk 26 ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_6 :
    m7a_22abba_evBoxOk 26 ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_7 :
    m7a_22abba_evBoxOk 26 ⟨33, 34, 1, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_8 :
    m7a_22abba_evBoxOk 26 ⟨34, 35, 1, 7, 5, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_9 :
    m7a_22abba_evBoxOk 26 ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_10 :
    m7a_22abba_evBoxOk 26 ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_11 :
    m7a_22abba_evBoxOk 26 ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_12 :
    m7a_22abba_evBoxOk 26 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_13 :
    m7a_22abba_evBoxOk 26 ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_14 :
    m7a_22abba_evBoxOk 26 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_15 :
    m7a_22abba_evBoxOk 26 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_16 :
    m7a_22abba_evBoxOk 26 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_17 :
    m7a_22abba_evBoxOk 26 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_18 :
    m7a_22abba_evBoxOk 26 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_19 :
    m7a_22abba_evBoxOk 26 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_20 :
    m7a_22abba_evBoxOk 26 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_21 :
    m7a_22abba_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      26 48 1 27 1 m7a_22abba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev26_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev28_0 :
    m7a_22abba_evBoxOk 28 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_1 :
    m7a_22abba_evBoxOk 28 ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_2 :
    m7a_22abba_evBoxOk 28 ⟨61, 63, 2, 9, 5, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_3 :
    m7a_22abba_evBoxOk 28 ⟨63, 65, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_4 :
    m7a_22abba_evBoxOk 28 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_5 :
    m7a_22abba_evBoxOk 28 ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_6 :
    m7a_22abba_evBoxOk 28 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_7 :
    m7a_22abba_evBoxOk 28 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_8 :
    m7a_22abba_evBoxOk 28 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_9 :
    m7a_22abba_evBoxOk 28 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_10 :
    m7a_22abba_evBoxOk 28 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_11 :
    m7a_22abba_evBoxOk 28 ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_12 :
    m7a_22abba_evBoxOk 28 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_13 :
    m7a_22abba_evBoxOk 28 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_14 :
    m7a_22abba_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_15 :
    m7a_22abba_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_16 :
    m7a_22abba_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_17 :
    m7a_22abba_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_18 :
    m7a_22abba_evBoxOk 28 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_19 :
    m7a_22abba_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      28 48 1 29 1 m7a_22abba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev28_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev30_0 :
    m7a_22abba_evBoxOk 30 ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_1 :
    m7a_22abba_evBoxOk 30 ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_2 :
    m7a_22abba_evBoxOk 30 ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_3 :
    m7a_22abba_evBoxOk 30 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_4 :
    m7a_22abba_evBoxOk 30 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_5 :
    m7a_22abba_evBoxOk 30 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_6 :
    m7a_22abba_evBoxOk 30 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_7 :
    m7a_22abba_evBoxOk 30 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_8 :
    m7a_22abba_evBoxOk 30 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_9 :
    m7a_22abba_evBoxOk 30 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_10 :
    m7a_22abba_evBoxOk 30 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_11 :
    m7a_22abba_evBoxOk 30 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_12 :
    m7a_22abba_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_13 :
    m7a_22abba_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_14 :
    m7a_22abba_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_15 :
    m7a_22abba_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_16 :
    m7a_22abba_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      30 48 1 31 1 m7a_22abba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev30_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev32_0 :
    m7a_22abba_evBoxOk 32 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_1 :
    m7a_22abba_evBoxOk 32 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_2 :
    m7a_22abba_evBoxOk 32 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_3 :
    m7a_22abba_evBoxOk 32 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_4 :
    m7a_22abba_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_5 :
    m7a_22abba_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_6 :
    m7a_22abba_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_7 :
    m7a_22abba_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_8 :
    m7a_22abba_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_9 :
    m7a_22abba_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_10 :
    m7a_22abba_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_11 :
    m7a_22abba_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_12 :
    m7a_22abba_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_13 :
    m7a_22abba_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_14 :
    m7a_22abba_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      32 48 1 33 1 m7a_22abba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev32_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev34_0 :
    m7a_22abba_evBoxOk 34 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_1 :
    m7a_22abba_evBoxOk 34 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_2 :
    m7a_22abba_evBoxOk 34 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_3 :
    m7a_22abba_evBoxOk 34 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_4 :
    m7a_22abba_evBoxOk 34 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_5 :
    m7a_22abba_evBoxOk 34 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_6 :
    m7a_22abba_evBoxOk 34 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_7 :
    m7a_22abba_evBoxOk 34 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_8 :
    m7a_22abba_evBoxOk 34 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_9 :
    m7a_22abba_evBoxOk 34 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_10 :
    m7a_22abba_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_11 :
    m7a_22abba_evBoxOk 34 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_12 :
    m7a_22abba_evBoxOk 34 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      34 48 1 35 1 m7a_22abba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev34_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev36_0 :
    m7a_22abba_evBoxOk 36 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_1 :
    m7a_22abba_evBoxOk 36 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_2 :
    m7a_22abba_evBoxOk 36 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_3 :
    m7a_22abba_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_4 :
    m7a_22abba_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_5 :
    m7a_22abba_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_6 :
    m7a_22abba_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_7 :
    m7a_22abba_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_8 :
    m7a_22abba_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_9 :
    m7a_22abba_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_10 :
    m7a_22abba_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      36 48 1 37 1 m7a_22abba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev38_0 :
    m7a_22abba_evBoxOk 38 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_1 :
    m7a_22abba_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_2 :
    m7a_22abba_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_3 :
    m7a_22abba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_4 :
    m7a_22abba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_5 :
    m7a_22abba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_6 :
    m7a_22abba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_7 :
    m7a_22abba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_8 :
    m7a_22abba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      38 48 1 39 1 m7a_22abba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev40_0 :
    m7a_22abba_evBoxOk 40 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_1 :
    m7a_22abba_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_2 :
    m7a_22abba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_3 :
    m7a_22abba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_4 :
    m7a_22abba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_5 :
    m7a_22abba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_6 :
    m7a_22abba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      40 48 1 41 1 m7a_22abba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev42_0 :
    m7a_22abba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev42_1 :
    m7a_22abba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev42_2 :
    m7a_22abba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev42_3 :
    m7a_22abba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev42_4 :
    m7a_22abba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      42 48 1 43 1 m7a_22abba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev44_0 :
    m7a_22abba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev44_1 :
    m7a_22abba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev44_2 :
    m7a_22abba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      44 48 1 45 1 m7a_22abba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_22abba_ev46_0 :
    m7a_22abba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_22abba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      m7a_22abba_hsI m7a_22abba_hσI m7a_22abba_heI
      46 48 1 47 1 m7a_22abba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_22abba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7a_22abba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7a_22abba_m11 m7a_22abba_m12 m7a_22abba_m22
      m7a_22abba_m11Col m7a_22abba_m12Col m7a_22abba_m22Col
      4114 4117 9770 9780 8000
      48 1 m7a_22abba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7a_22abba_ev0_ok
  | 1 => exact m7a_22abba_ev2_ok
  | 2 => exact m7a_22abba_ev4_ok
  | 3 => exact m7a_22abba_ev6_ok
  | 4 => exact m7a_22abba_ev8_ok
  | 5 => exact m7a_22abba_ev10_ok
  | 6 => exact m7a_22abba_ev12_ok
  | 7 => exact m7a_22abba_ev14_ok
  | 8 => exact m7a_22abba_ev16_ok
  | 9 => exact m7a_22abba_ev18_ok
  | 10 => exact m7a_22abba_ev20_ok
  | 11 => exact m7a_22abba_ev22_ok
  | 12 => exact m7a_22abba_ev24_ok
  | 13 => exact m7a_22abba_ev26_ok
  | 14 => exact m7a_22abba_ev28_ok
  | 15 => exact m7a_22abba_ev30_ok
  | 16 => exact m7a_22abba_ev32_ok
  | 17 => exact m7a_22abba_ev34_ok
  | 18 => exact m7a_22abba_ev36_ok
  | 19 => exact m7a_22abba_ev38_ok
  | 20 => exact m7a_22abba_ev40_ok
  | 21 => exact m7a_22abba_ev42_ok
  | 22 => exact m7a_22abba_ev44_ok
  | 23 => exact m7a_22abba_ev46_ok
  | _ + 24 => simp [m7a_22abba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
