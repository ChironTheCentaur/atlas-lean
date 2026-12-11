/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even13

/-!
# Mixed Even (Final) for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..46]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_ev30_0 :
    hr1l_00_evBoxOk 30 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_1 :
    hr1l_00_evBoxOk 30 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_2 :
    hr1l_00_evBoxOk 30 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_3 :
    hr1l_00_evBoxOk 30 ⟨65, 66, 2, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_4 :
    hr1l_00_evBoxOk 30 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_5 :
    hr1l_00_evBoxOk 30 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_6 :
    hr1l_00_evBoxOk 30 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_7 :
    hr1l_00_evBoxOk 30 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_8 :
    hr1l_00_evBoxOk 30 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_9 :
    hr1l_00_evBoxOk 30 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_10 :
    hr1l_00_evBoxOk 30 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_11 :
    hr1l_00_evBoxOk 30 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_12 :
    hr1l_00_evBoxOk 30 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_13 :
    hr1l_00_evBoxOk 30 ⟨75, 77, 2, 6, 6, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_14 :
    hr1l_00_evBoxOk 30 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_15 :
    hr1l_00_evBoxOk 30 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_16 :
    hr1l_00_evBoxOk 30 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_17 :
    hr1l_00_evBoxOk 30 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_18 :
    hr1l_00_evBoxOk 30 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_19 :
    hr1l_00_evBoxOk 30 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_20 :
    hr1l_00_evBoxOk 30 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_21 :
    hr1l_00_evBoxOk 30 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_22 :
    hr1l_00_evBoxOk 30 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_23 :
    hr1l_00_evBoxOk 30 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      30 48 1 31 1 hr1l_00_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev30_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev32_0 :
    hr1l_00_evBoxOk 32 ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_1 :
    hr1l_00_evBoxOk 32 ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_2 :
    hr1l_00_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_3 :
    hr1l_00_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_4 :
    hr1l_00_evBoxOk 32 ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_5 :
    hr1l_00_evBoxOk 32 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_6 :
    hr1l_00_evBoxOk 32 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_7 :
    hr1l_00_evBoxOk 32 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_8 :
    hr1l_00_evBoxOk 32 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_9 :
    hr1l_00_evBoxOk 32 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_10 :
    hr1l_00_evBoxOk 32 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_11 :
    hr1l_00_evBoxOk 32 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_12 :
    hr1l_00_evBoxOk 32 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_13 :
    hr1l_00_evBoxOk 32 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_14 :
    hr1l_00_evBoxOk 32 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_15 :
    hr1l_00_evBoxOk 32 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_16 :
    hr1l_00_evBoxOk 32 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      32 48 1 33 1 hr1l_00_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev32_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev34_0 :
    hr1l_00_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_1 :
    hr1l_00_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_2 :
    hr1l_00_evBoxOk 34 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_3 :
    hr1l_00_evBoxOk 34 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_4 :
    hr1l_00_evBoxOk 34 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_5 :
    hr1l_00_evBoxOk 34 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_6 :
    hr1l_00_evBoxOk 34 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_7 :
    hr1l_00_evBoxOk 34 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_8 :
    hr1l_00_evBoxOk 34 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_9 :
    hr1l_00_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_10 :
    hr1l_00_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_11 :
    hr1l_00_evBoxOk 34 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_12 :
    hr1l_00_evBoxOk 34 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_13 :
    hr1l_00_evBoxOk 34 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      34 48 1 35 1 hr1l_00_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev34_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev36_0 :
    hr1l_00_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_1 :
    hr1l_00_evBoxOk 36 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_2 :
    hr1l_00_evBoxOk 36 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_3 :
    hr1l_00_evBoxOk 36 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_4 :
    hr1l_00_evBoxOk 36 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_5 :
    hr1l_00_evBoxOk 36 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_6 :
    hr1l_00_evBoxOk 36 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_7 :
    hr1l_00_evBoxOk 36 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_8 :
    hr1l_00_evBoxOk 36 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_9 :
    hr1l_00_evBoxOk 36 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_10 :
    hr1l_00_evBoxOk 36 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_11 :
    hr1l_00_evBoxOk 36 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      36 48 1 37 1 hr1l_00_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev38_0 :
    hr1l_00_evBoxOk 38 ⟨39, 40, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_1 :
    hr1l_00_evBoxOk 38 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_2 :
    hr1l_00_evBoxOk 38 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_3 :
    hr1l_00_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_4 :
    hr1l_00_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_5 :
    hr1l_00_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_6 :
    hr1l_00_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_7 :
    hr1l_00_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_8 :
    hr1l_00_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      38 48 1 39 1 hr1l_00_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev40_0 :
    hr1l_00_evBoxOk 40 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_1 :
    hr1l_00_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_2 :
    hr1l_00_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_3 :
    hr1l_00_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_4 :
    hr1l_00_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_5 :
    hr1l_00_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_6 :
    hr1l_00_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      40 48 1 41 1 hr1l_00_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev42_0 :
    hr1l_00_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev42_1 :
    hr1l_00_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev42_2 :
    hr1l_00_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev42_3 :
    hr1l_00_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev42_4 :
    hr1l_00_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      42 48 1 43 1 hr1l_00_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev44_0 :
    hr1l_00_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev44_1 :
    hr1l_00_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev44_2 :
    hr1l_00_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      44 48 1 45 1 hr1l_00_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev46_0 :
    hr1l_00_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      46 48 1 47 1 hr1l_00_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem hr1l_00_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      2057 2058 5472 5478 4000
      48 1 hr1l_00_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact hr1l_00_ev0_ok
  | 1 => exact hr1l_00_ev2_ok
  | 2 => exact hr1l_00_ev4_ok
  | 3 => exact hr1l_00_ev6_ok
  | 4 => exact hr1l_00_ev8_ok
  | 5 => exact hr1l_00_ev10_ok
  | 6 => exact hr1l_00_ev12_ok
  | 7 => exact hr1l_00_ev14_ok
  | 8 => exact hr1l_00_ev16_ok
  | 9 => exact hr1l_00_ev18_ok
  | 10 => exact hr1l_00_ev20_ok
  | 11 => exact hr1l_00_ev22_ok
  | 12 => exact hr1l_00_ev24_ok
  | 13 => exact hr1l_00_ev26_ok
  | 14 => exact hr1l_00_ev28_ok
  | 15 => exact hr1l_00_ev30_ok
  | 16 => exact hr1l_00_ev32_ok
  | 17 => exact hr1l_00_ev34_ok
  | 18 => exact hr1l_00_ev36_ok
  | 19 => exact hr1l_00_ev38_ok
  | 20 => exact hr1l_00_ev40_ok
  | 21 => exact hr1l_00_ev42_ok
  | 22 => exact hr1l_00_ev44_ok
  | 23 => exact hr1l_00_ev46_ok
  | _ + 24 => simp [hr1l_00_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
