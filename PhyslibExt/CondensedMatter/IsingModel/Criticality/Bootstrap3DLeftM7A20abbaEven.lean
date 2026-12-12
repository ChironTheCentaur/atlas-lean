/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaEven10

/-!
# Mixed Even (Final) for `[0.51425,0.514625]x[1.21125,1.2125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..46]` for `m7a_20abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_20abba_ev30_0 :
    m7a_20abba_evBoxOk 30 ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_1 :
    m7a_20abba_evBoxOk 30 ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_2 :
    m7a_20abba_evBoxOk 30 ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_3 :
    m7a_20abba_evBoxOk 30 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_4 :
    m7a_20abba_evBoxOk 30 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_5 :
    m7a_20abba_evBoxOk 30 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_6 :
    m7a_20abba_evBoxOk 30 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_7 :
    m7a_20abba_evBoxOk 30 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_8 :
    m7a_20abba_evBoxOk 30 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_9 :
    m7a_20abba_evBoxOk 30 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_10 :
    m7a_20abba_evBoxOk 30 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_11 :
    m7a_20abba_evBoxOk 30 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_12 :
    m7a_20abba_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_13 :
    m7a_20abba_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_14 :
    m7a_20abba_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_15 :
    m7a_20abba_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_16 :
    m7a_20abba_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      30 48 1 31 1 m7a_20abba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev30_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev32_0 :
    m7a_20abba_evBoxOk 32 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_1 :
    m7a_20abba_evBoxOk 32 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_2 :
    m7a_20abba_evBoxOk 32 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_3 :
    m7a_20abba_evBoxOk 32 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_4 :
    m7a_20abba_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_5 :
    m7a_20abba_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_6 :
    m7a_20abba_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_7 :
    m7a_20abba_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_8 :
    m7a_20abba_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_9 :
    m7a_20abba_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_10 :
    m7a_20abba_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_11 :
    m7a_20abba_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_12 :
    m7a_20abba_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_13 :
    m7a_20abba_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_14 :
    m7a_20abba_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      32 48 1 33 1 m7a_20abba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev32_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev34_0 :
    m7a_20abba_evBoxOk 34 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_1 :
    m7a_20abba_evBoxOk 34 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_2 :
    m7a_20abba_evBoxOk 34 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_3 :
    m7a_20abba_evBoxOk 34 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_4 :
    m7a_20abba_evBoxOk 34 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_5 :
    m7a_20abba_evBoxOk 34 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_6 :
    m7a_20abba_evBoxOk 34 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_7 :
    m7a_20abba_evBoxOk 34 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_8 :
    m7a_20abba_evBoxOk 34 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_9 :
    m7a_20abba_evBoxOk 34 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_10 :
    m7a_20abba_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_11 :
    m7a_20abba_evBoxOk 34 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_12 :
    m7a_20abba_evBoxOk 34 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      34 48 1 35 1 m7a_20abba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev34_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev36_0 :
    m7a_20abba_evBoxOk 36 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_1 :
    m7a_20abba_evBoxOk 36 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_2 :
    m7a_20abba_evBoxOk 36 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_3 :
    m7a_20abba_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_4 :
    m7a_20abba_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_5 :
    m7a_20abba_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_6 :
    m7a_20abba_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_7 :
    m7a_20abba_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_8 :
    m7a_20abba_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_9 :
    m7a_20abba_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_10 :
    m7a_20abba_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      36 48 1 37 1 m7a_20abba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev38_0 :
    m7a_20abba_evBoxOk 38 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_1 :
    m7a_20abba_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_2 :
    m7a_20abba_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_3 :
    m7a_20abba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_4 :
    m7a_20abba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_5 :
    m7a_20abba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_6 :
    m7a_20abba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_7 :
    m7a_20abba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_8 :
    m7a_20abba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      38 48 1 39 1 m7a_20abba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev40_0 :
    m7a_20abba_evBoxOk 40 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_1 :
    m7a_20abba_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_2 :
    m7a_20abba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_3 :
    m7a_20abba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_4 :
    m7a_20abba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_5 :
    m7a_20abba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_6 :
    m7a_20abba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      40 48 1 41 1 m7a_20abba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev42_0 :
    m7a_20abba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev42_1 :
    m7a_20abba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev42_2 :
    m7a_20abba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev42_3 :
    m7a_20abba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev42_4 :
    m7a_20abba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      42 48 1 43 1 m7a_20abba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev44_0 :
    m7a_20abba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev44_1 :
    m7a_20abba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev44_2 :
    m7a_20abba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      44 48 1 45 1 m7a_20abba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_20abba_ev46_0 :
    m7a_20abba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_20abba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      m7a_20abba_hsI m7a_20abba_hσI m7a_20abba_heI
      46 48 1 47 1 m7a_20abba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7a_20abba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7a_20abba_m11 m7a_20abba_m12 m7a_20abba_m22
      m7a_20abba_m11Col m7a_20abba_m12Col m7a_20abba_m22Col
      4114 4117 9690 9700 8000
      48 1 m7a_20abba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7a_20abba_ev0_ok
  | 1 => exact m7a_20abba_ev2_ok
  | 2 => exact m7a_20abba_ev4_ok
  | 3 => exact m7a_20abba_ev6_ok
  | 4 => exact m7a_20abba_ev8_ok
  | 5 => exact m7a_20abba_ev10_ok
  | 6 => exact m7a_20abba_ev12_ok
  | 7 => exact m7a_20abba_ev14_ok
  | 8 => exact m7a_20abba_ev16_ok
  | 9 => exact m7a_20abba_ev18_ok
  | 10 => exact m7a_20abba_ev20_ok
  | 11 => exact m7a_20abba_ev22_ok
  | 12 => exact m7a_20abba_ev24_ok
  | 13 => exact m7a_20abba_ev26_ok
  | 14 => exact m7a_20abba_ev28_ok
  | 15 => exact m7a_20abba_ev30_ok
  | 16 => exact m7a_20abba_ev32_ok
  | 17 => exact m7a_20abba_ev34_ok
  | 18 => exact m7a_20abba_ev36_ok
  | 19 => exact m7a_20abba_ev38_ok
  | 20 => exact m7a_20abba_ev40_ok
  | 21 => exact m7a_20abba_ev42_ok
  | 22 => exact m7a_20abba_ev44_ok
  | 23 => exact m7a_20abba_ev46_ok
  | _ + 24 => simp [m7a_20abba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
