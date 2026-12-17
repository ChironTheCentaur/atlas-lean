/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A00bEven12

/-!
# Mixed Even (Final) for `[0.515,0.516]x[1.2025,1.205]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..46]` for `m8a_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_00b_ev32_0 :
    m8a_00b_evBoxOk 32 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_1 :
    m8a_00b_evBoxOk 32 ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_2 :
    m8a_00b_evBoxOk 32 ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_3 :
    m8a_00b_evBoxOk 32 ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_4 :
    m8a_00b_evBoxOk 32 ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_5 :
    m8a_00b_evBoxOk 32 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_6 :
    m8a_00b_evBoxOk 32 ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_7 :
    m8a_00b_evBoxOk 32 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_8 :
    m8a_00b_evBoxOk 32 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_9 :
    m8a_00b_evBoxOk 32 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_10 :
    m8a_00b_evBoxOk 32 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_11 :
    m8a_00b_evBoxOk 32 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_12 :
    m8a_00b_evBoxOk 32 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_13 :
    m8a_00b_evBoxOk 32 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_14 :
    m8a_00b_evBoxOk 32 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      32 48 1 33 1 m8a_00b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev32_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev34_0 :
    m8a_00b_evBoxOk 34 ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_1 :
    m8a_00b_evBoxOk 34 ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_2 :
    m8a_00b_evBoxOk 34 ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_3 :
    m8a_00b_evBoxOk 34 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_4 :
    m8a_00b_evBoxOk 34 ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_5 :
    m8a_00b_evBoxOk 34 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_6 :
    m8a_00b_evBoxOk 34 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_7 :
    m8a_00b_evBoxOk 34 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_8 :
    m8a_00b_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_9 :
    m8a_00b_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_10 :
    m8a_00b_evBoxOk 34 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_11 :
    m8a_00b_evBoxOk 34 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_12 :
    m8a_00b_evBoxOk 34 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      34 48 1 35 1 m8a_00b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev34_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev36_0 :
    m8a_00b_evBoxOk 36 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_1 :
    m8a_00b_evBoxOk 36 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_2 :
    m8a_00b_evBoxOk 36 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_3 :
    m8a_00b_evBoxOk 36 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_4 :
    m8a_00b_evBoxOk 36 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_5 :
    m8a_00b_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_6 :
    m8a_00b_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_7 :
    m8a_00b_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_8 :
    m8a_00b_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_9 :
    m8a_00b_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_10 :
    m8a_00b_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      36 48 1 37 1 m8a_00b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev38_0 :
    m8a_00b_evBoxOk 38 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_1 :
    m8a_00b_evBoxOk 38 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_2 :
    m8a_00b_evBoxOk 38 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_3 :
    m8a_00b_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_4 :
    m8a_00b_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_5 :
    m8a_00b_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_6 :
    m8a_00b_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_7 :
    m8a_00b_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_8 :
    m8a_00b_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      38 48 1 39 1 m8a_00b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev40_0 :
    m8a_00b_evBoxOk 40 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_1 :
    m8a_00b_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_2 :
    m8a_00b_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_3 :
    m8a_00b_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_4 :
    m8a_00b_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_5 :
    m8a_00b_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_6 :
    m8a_00b_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      40 48 1 41 1 m8a_00b_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev42_0 :
    m8a_00b_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev42_1 :
    m8a_00b_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev42_2 :
    m8a_00b_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev42_3 :
    m8a_00b_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev42_4 :
    m8a_00b_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      42 48 1 43 1 m8a_00b_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev44_0 :
    m8a_00b_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev44_1 :
    m8a_00b_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev44_2 :
    m8a_00b_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      44 48 1 45 1 m8a_00b_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_00b_ev46_0 :
    m8a_00b_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_00b_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      m8a_00b_hsI m8a_00b_hσI m8a_00b_heI
      46 48 1 47 1 m8a_00b_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_00b_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m8a_00b_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m8a_00b_m11 m8a_00b_m12 m8a_00b_m22
      m8a_00b_m11Col m8a_00b_m12Col m8a_00b_m22Col
      1030 1032 2405 2410 2000
      48 1 m8a_00b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m8a_00b_ev0_ok
  | 1 => exact m8a_00b_ev2_ok
  | 2 => exact m8a_00b_ev4_ok
  | 3 => exact m8a_00b_ev6_ok
  | 4 => exact m8a_00b_ev8_ok
  | 5 => exact m8a_00b_ev10_ok
  | 6 => exact m8a_00b_ev12_ok
  | 7 => exact m8a_00b_ev14_ok
  | 8 => exact m8a_00b_ev16_ok
  | 9 => exact m8a_00b_ev18_ok
  | 10 => exact m8a_00b_ev20_ok
  | 11 => exact m8a_00b_ev22_ok
  | 12 => exact m8a_00b_ev24_ok
  | 13 => exact m8a_00b_ev26_ok
  | 14 => exact m8a_00b_ev28_ok
  | 15 => exact m8a_00b_ev30_ok
  | 16 => exact m8a_00b_ev32_ok
  | 17 => exact m8a_00b_ev34_ok
  | 18 => exact m8a_00b_ev36_ok
  | 19 => exact m8a_00b_ev38_ok
  | 20 => exact m8a_00b_ev40_ok
  | 21 => exact m8a_00b_ev42_ok
  | 22 => exact m8a_00b_ev44_ok
  | 23 => exact m8a_00b_ev46_ok
  | _ + 24 => simp [m8a_00b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
