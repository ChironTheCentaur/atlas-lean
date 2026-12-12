/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbEven8

/-!
# Mixed Even (Final) for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..46]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_ev26_0 :
    m9t09_04bbabb_evBoxOk 26 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_1 :
    m9t09_04bbabb_evBoxOk 26 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_2 :
    m9t09_04bbabb_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_3 :
    m9t09_04bbabb_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_4 :
    m9t09_04bbabb_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_5 :
    m9t09_04bbabb_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_6 :
    m9t09_04bbabb_evBoxOk 26 ⟨30, 31, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_7 :
    m9t09_04bbabb_evBoxOk 26 ⟨31, 32, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_8 :
    m9t09_04bbabb_evBoxOk 26 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_9 :
    m9t09_04bbabb_evBoxOk 26 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_10 :
    m9t09_04bbabb_evBoxOk 26 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_11 :
    m9t09_04bbabb_evBoxOk 26 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_12 :
    m9t09_04bbabb_evBoxOk 26 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_13 :
    m9t09_04bbabb_evBoxOk 26 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_14 :
    m9t09_04bbabb_evBoxOk 26 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_15 :
    m9t09_04bbabb_evBoxOk 26 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_16 :
    m9t09_04bbabb_evBoxOk 26 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_17 :
    m9t09_04bbabb_evBoxOk 26 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_18 :
    m9t09_04bbabb_evBoxOk 26 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_19 :
    m9t09_04bbabb_evBoxOk 26 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_20 :
    m9t09_04bbabb_evBoxOk 26 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_21 :
    m9t09_04bbabb_evBoxOk 26 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_22 :
    m9t09_04bbabb_evBoxOk 26 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_23 :
    m9t09_04bbabb_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      26 48 1 27 1 m9t09_04bbabb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev26_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev28_0 :
    m9t09_04bbabb_evBoxOk 28 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_1 :
    m9t09_04bbabb_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_2 :
    m9t09_04bbabb_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_3 :
    m9t09_04bbabb_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_4 :
    m9t09_04bbabb_evBoxOk 28 ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_5 :
    m9t09_04bbabb_evBoxOk 28 ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_6 :
    m9t09_04bbabb_evBoxOk 28 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_7 :
    m9t09_04bbabb_evBoxOk 28 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_8 :
    m9t09_04bbabb_evBoxOk 28 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_9 :
    m9t09_04bbabb_evBoxOk 28 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_10 :
    m9t09_04bbabb_evBoxOk 28 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_11 :
    m9t09_04bbabb_evBoxOk 28 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_12 :
    m9t09_04bbabb_evBoxOk 28 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_13 :
    m9t09_04bbabb_evBoxOk 28 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_14 :
    m9t09_04bbabb_evBoxOk 28 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_15 :
    m9t09_04bbabb_evBoxOk 28 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_16 :
    m9t09_04bbabb_evBoxOk 28 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_17 :
    m9t09_04bbabb_evBoxOk 28 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_18 :
    m9t09_04bbabb_evBoxOk 28 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_19 :
    m9t09_04bbabb_evBoxOk 28 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_20 :
    m9t09_04bbabb_evBoxOk 28 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      28 48 1 29 1 m9t09_04bbabb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev28_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev30_0 :
    m9t09_04bbabb_evBoxOk 30 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_1 :
    m9t09_04bbabb_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_2 :
    m9t09_04bbabb_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_3 :
    m9t09_04bbabb_evBoxOk 30 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_4 :
    m9t09_04bbabb_evBoxOk 30 ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_5 :
    m9t09_04bbabb_evBoxOk 30 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_6 :
    m9t09_04bbabb_evBoxOk 30 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_7 :
    m9t09_04bbabb_evBoxOk 30 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_8 :
    m9t09_04bbabb_evBoxOk 30 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_9 :
    m9t09_04bbabb_evBoxOk 30 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_10 :
    m9t09_04bbabb_evBoxOk 30 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_11 :
    m9t09_04bbabb_evBoxOk 30 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_12 :
    m9t09_04bbabb_evBoxOk 30 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_13 :
    m9t09_04bbabb_evBoxOk 30 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_14 :
    m9t09_04bbabb_evBoxOk 30 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_15 :
    m9t09_04bbabb_evBoxOk 30 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_16 :
    m9t09_04bbabb_evBoxOk 30 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_17 :
    m9t09_04bbabb_evBoxOk 30 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_18 :
    m9t09_04bbabb_evBoxOk 30 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      30 48 1 31 1 m9t09_04bbabb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev30_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev32_0 :
    m9t09_04bbabb_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_1 :
    m9t09_04bbabb_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_2 :
    m9t09_04bbabb_evBoxOk 32 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_3 :
    m9t09_04bbabb_evBoxOk 32 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_4 :
    m9t09_04bbabb_evBoxOk 32 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_5 :
    m9t09_04bbabb_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_6 :
    m9t09_04bbabb_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_7 :
    m9t09_04bbabb_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_8 :
    m9t09_04bbabb_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_9 :
    m9t09_04bbabb_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_10 :
    m9t09_04bbabb_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_11 :
    m9t09_04bbabb_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_12 :
    m9t09_04bbabb_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_13 :
    m9t09_04bbabb_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_14 :
    m9t09_04bbabb_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_15 :
    m9t09_04bbabb_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      32 48 1 33 1 m9t09_04bbabb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev32_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev34_0 :
    m9t09_04bbabb_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_1 :
    m9t09_04bbabb_evBoxOk 34 ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_2 :
    m9t09_04bbabb_evBoxOk 34 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_3 :
    m9t09_04bbabb_evBoxOk 34 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_4 :
    m9t09_04bbabb_evBoxOk 34 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_5 :
    m9t09_04bbabb_evBoxOk 34 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_6 :
    m9t09_04bbabb_evBoxOk 34 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_7 :
    m9t09_04bbabb_evBoxOk 34 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_8 :
    m9t09_04bbabb_evBoxOk 34 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_9 :
    m9t09_04bbabb_evBoxOk 34 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_10 :
    m9t09_04bbabb_evBoxOk 34 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_11 :
    m9t09_04bbabb_evBoxOk 34 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_12 :
    m9t09_04bbabb_evBoxOk 34 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      34 48 1 35 1 m9t09_04bbabb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev34_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev36_0 :
    m9t09_04bbabb_evBoxOk 36 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_1 :
    m9t09_04bbabb_evBoxOk 36 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_2 :
    m9t09_04bbabb_evBoxOk 36 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_3 :
    m9t09_04bbabb_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_4 :
    m9t09_04bbabb_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_5 :
    m9t09_04bbabb_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_6 :
    m9t09_04bbabb_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_7 :
    m9t09_04bbabb_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_8 :
    m9t09_04bbabb_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_9 :
    m9t09_04bbabb_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_10 :
    m9t09_04bbabb_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      36 48 1 37 1 m9t09_04bbabb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev38_0 :
    m9t09_04bbabb_evBoxOk 38 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_1 :
    m9t09_04bbabb_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_2 :
    m9t09_04bbabb_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_3 :
    m9t09_04bbabb_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_4 :
    m9t09_04bbabb_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_5 :
    m9t09_04bbabb_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_6 :
    m9t09_04bbabb_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_7 :
    m9t09_04bbabb_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_8 :
    m9t09_04bbabb_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      38 48 1 39 1 m9t09_04bbabb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev40_0 :
    m9t09_04bbabb_evBoxOk 40 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_1 :
    m9t09_04bbabb_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_2 :
    m9t09_04bbabb_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_3 :
    m9t09_04bbabb_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_4 :
    m9t09_04bbabb_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_5 :
    m9t09_04bbabb_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_6 :
    m9t09_04bbabb_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      40 48 1 41 1 m9t09_04bbabb_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev42_0 :
    m9t09_04bbabb_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev42_1 :
    m9t09_04bbabb_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev42_2 :
    m9t09_04bbabb_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev42_3 :
    m9t09_04bbabb_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev42_4 :
    m9t09_04bbabb_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      42 48 1 43 1 m9t09_04bbabb_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev44_0 :
    m9t09_04bbabb_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev44_1 :
    m9t09_04bbabb_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev44_2 :
    m9t09_04bbabb_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      44 48 1 45 1 m9t09_04bbabb_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_ev46_0 :
    m9t09_04bbabb_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      m9t09_04bbabb_hsI m9t09_04bbabb_hσI m9t09_04bbabb_heI
      46 48 1 47 1 m9t09_04bbabb_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9t09_04bbabb_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_m11 m9t09_04bbabb_m12 m9t09_04bbabb_m22
      m9t09_04bbabb_m11Col m9t09_04bbabb_m12Col m9t09_04bbabb_m22Col
      4135 4136 11201 11202 8000
      48 1 m9t09_04bbabb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9t09_04bbabb_ev0_ok
  | 1 => exact m9t09_04bbabb_ev2_ok
  | 2 => exact m9t09_04bbabb_ev4_ok
  | 3 => exact m9t09_04bbabb_ev6_ok
  | 4 => exact m9t09_04bbabb_ev8_ok
  | 5 => exact m9t09_04bbabb_ev10_ok
  | 6 => exact m9t09_04bbabb_ev12_ok
  | 7 => exact m9t09_04bbabb_ev14_ok
  | 8 => exact m9t09_04bbabb_ev16_ok
  | 9 => exact m9t09_04bbabb_ev18_ok
  | 10 => exact m9t09_04bbabb_ev20_ok
  | 11 => exact m9t09_04bbabb_ev22_ok
  | 12 => exact m9t09_04bbabb_ev24_ok
  | 13 => exact m9t09_04bbabb_ev26_ok
  | 14 => exact m9t09_04bbabb_ev28_ok
  | 15 => exact m9t09_04bbabb_ev30_ok
  | 16 => exact m9t09_04bbabb_ev32_ok
  | 17 => exact m9t09_04bbabb_ev34_ok
  | 18 => exact m9t09_04bbabb_ev36_ok
  | 19 => exact m9t09_04bbabb_ev38_ok
  | 20 => exact m9t09_04bbabb_ev40_ok
  | 21 => exact m9t09_04bbabb_ev42_ok
  | 22 => exact m9t09_04bbabb_ev44_ok
  | 23 => exact m9t09_04bbabb_ev46_ok
  | _ + 24 => simp [m9t09_04bbabb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
