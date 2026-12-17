/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbEven13

/-!
# Mixed Even (Final) for `[0.51425,0.515]x[1.354688,1.355625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..46]` for `m7bbco_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00abb_ev30_0 :
    m7bbco_00abb_evBoxOk 30 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_1 :
    m7bbco_00abb_evBoxOk 30 ⟨63, 64, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_2 :
    m7bbco_00abb_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_3 :
    m7bbco_00abb_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_4 :
    m7bbco_00abb_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_5 :
    m7bbco_00abb_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_6 :
    m7bbco_00abb_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_7 :
    m7bbco_00abb_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_8 :
    m7bbco_00abb_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_9 :
    m7bbco_00abb_evBoxOk 30 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_10 :
    m7bbco_00abb_evBoxOk 30 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_11 :
    m7bbco_00abb_evBoxOk 30 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_12 :
    m7bbco_00abb_evBoxOk 30 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_13 :
    m7bbco_00abb_evBoxOk 30 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_14 :
    m7bbco_00abb_evBoxOk 30 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_15 :
    m7bbco_00abb_evBoxOk 30 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_16 :
    m7bbco_00abb_evBoxOk 30 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_17 :
    m7bbco_00abb_evBoxOk 30 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_18 :
    m7bbco_00abb_evBoxOk 30 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_19 :
    m7bbco_00abb_evBoxOk 30 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_20 :
    m7bbco_00abb_evBoxOk 30 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_21 :
    m7bbco_00abb_evBoxOk 30 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      30 48 1 31 1 m7bbco_00abb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev30_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev32_0 :
    m7bbco_00abb_evBoxOk 32 ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_1 :
    m7bbco_00abb_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_2 :
    m7bbco_00abb_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_3 :
    m7bbco_00abb_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_4 :
    m7bbco_00abb_evBoxOk 32 ⟨35, 36, 1, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_5 :
    m7bbco_00abb_evBoxOk 32 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_6 :
    m7bbco_00abb_evBoxOk 32 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_7 :
    m7bbco_00abb_evBoxOk 32 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_8 :
    m7bbco_00abb_evBoxOk 32 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_9 :
    m7bbco_00abb_evBoxOk 32 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_10 :
    m7bbco_00abb_evBoxOk 32 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_11 :
    m7bbco_00abb_evBoxOk 32 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_12 :
    m7bbco_00abb_evBoxOk 32 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_13 :
    m7bbco_00abb_evBoxOk 32 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_14 :
    m7bbco_00abb_evBoxOk 32 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_15 :
    m7bbco_00abb_evBoxOk 32 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_16 :
    m7bbco_00abb_evBoxOk 32 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      32 48 1 33 1 m7bbco_00abb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev32_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev34_0 :
    m7bbco_00abb_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_1 :
    m7bbco_00abb_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_2 :
    m7bbco_00abb_evBoxOk 34 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_3 :
    m7bbco_00abb_evBoxOk 34 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_4 :
    m7bbco_00abb_evBoxOk 34 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_5 :
    m7bbco_00abb_evBoxOk 34 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_6 :
    m7bbco_00abb_evBoxOk 34 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_7 :
    m7bbco_00abb_evBoxOk 34 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_8 :
    m7bbco_00abb_evBoxOk 34 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_9 :
    m7bbco_00abb_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_10 :
    m7bbco_00abb_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_11 :
    m7bbco_00abb_evBoxOk 34 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_12 :
    m7bbco_00abb_evBoxOk 34 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_13 :
    m7bbco_00abb_evBoxOk 34 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      34 48 1 35 1 m7bbco_00abb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev34_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev36_0 :
    m7bbco_00abb_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_1 :
    m7bbco_00abb_evBoxOk 36 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_2 :
    m7bbco_00abb_evBoxOk 36 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_3 :
    m7bbco_00abb_evBoxOk 36 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_4 :
    m7bbco_00abb_evBoxOk 36 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_5 :
    m7bbco_00abb_evBoxOk 36 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_6 :
    m7bbco_00abb_evBoxOk 36 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_7 :
    m7bbco_00abb_evBoxOk 36 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_8 :
    m7bbco_00abb_evBoxOk 36 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_9 :
    m7bbco_00abb_evBoxOk 36 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_10 :
    m7bbco_00abb_evBoxOk 36 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_11 :
    m7bbco_00abb_evBoxOk 36 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      36 48 1 37 1 m7bbco_00abb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev38_0 :
    m7bbco_00abb_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_1 :
    m7bbco_00abb_evBoxOk 38 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_2 :
    m7bbco_00abb_evBoxOk 38 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_3 :
    m7bbco_00abb_evBoxOk 38 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_4 :
    m7bbco_00abb_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_5 :
    m7bbco_00abb_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_6 :
    m7bbco_00abb_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_7 :
    m7bbco_00abb_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_8 :
    m7bbco_00abb_evBoxOk 38 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_9 :
    m7bbco_00abb_evBoxOk 38 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      38 48 1 39 1 m7bbco_00abb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev40_0 :
    m7bbco_00abb_evBoxOk 40 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_1 :
    m7bbco_00abb_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_2 :
    m7bbco_00abb_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_3 :
    m7bbco_00abb_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_4 :
    m7bbco_00abb_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_5 :
    m7bbco_00abb_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_6 :
    m7bbco_00abb_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      40 48 1 41 1 m7bbco_00abb_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev42_0 :
    m7bbco_00abb_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev42_1 :
    m7bbco_00abb_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev42_2 :
    m7bbco_00abb_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev42_3 :
    m7bbco_00abb_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev42_4 :
    m7bbco_00abb_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      42 48 1 43 1 m7bbco_00abb_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev44_0 :
    m7bbco_00abb_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev44_1 :
    m7bbco_00abb_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev44_2 :
    m7bbco_00abb_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      44 48 1 45 1 m7bbco_00abb_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbco_00abb_ev46_0 :
    m7bbco_00abb_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      m7bbco_00abb_hsI m7bbco_00abb_hσI m7bbco_00abb_heI
      46 48 1 47 1 m7bbco_00abb_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7bbco_00abb_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_m11 m7bbco_00abb_m12 m7bbco_00abb_m22
      m7bbco_00abb_m11Col m7bbco_00abb_m12Col m7bbco_00abb_m22Col
      8228 8240 21675 21690 16000
      48 1 m7bbco_00abb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7bbco_00abb_ev0_ok
  | 1 => exact m7bbco_00abb_ev2_ok
  | 2 => exact m7bbco_00abb_ev4_ok
  | 3 => exact m7bbco_00abb_ev6_ok
  | 4 => exact m7bbco_00abb_ev8_ok
  | 5 => exact m7bbco_00abb_ev10_ok
  | 6 => exact m7bbco_00abb_ev12_ok
  | 7 => exact m7bbco_00abb_ev14_ok
  | 8 => exact m7bbco_00abb_ev16_ok
  | 9 => exact m7bbco_00abb_ev18_ok
  | 10 => exact m7bbco_00abb_ev20_ok
  | 11 => exact m7bbco_00abb_ev22_ok
  | 12 => exact m7bbco_00abb_ev24_ok
  | 13 => exact m7bbco_00abb_ev26_ok
  | 14 => exact m7bbco_00abb_ev28_ok
  | 15 => exact m7bbco_00abb_ev30_ok
  | 16 => exact m7bbco_00abb_ev32_ok
  | 17 => exact m7bbco_00abb_ev34_ok
  | 18 => exact m7bbco_00abb_ev36_ok
  | 19 => exact m7bbco_00abb_ev38_ok
  | 20 => exact m7bbco_00abb_ev40_ok
  | 21 => exact m7bbco_00abb_ev42_ok
  | 22 => exact m7bbco_00abb_ev44_ok
  | 23 => exact m7bbco_00abb_ev46_ok
  | _ + 24 => simp [m7bbco_00abb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
