/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven8

/-!
# Mixed Even (Final) for `[0.515,0.51525]x[1.3965,1.39675]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..46]` for `m9t07p_00aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_00aaa_ev26_0 :
    m9t07p_00aaa_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_1 :
    m9t07p_00aaa_evBoxOk 26 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_2 :
    m9t07p_00aaa_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_3 :
    m9t07p_00aaa_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_4 :
    m9t07p_00aaa_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_5 :
    m9t07p_00aaa_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_6 :
    m9t07p_00aaa_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_7 :
    m9t07p_00aaa_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_8 :
    m9t07p_00aaa_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_9 :
    m9t07p_00aaa_evBoxOk 26 ⟨63, 65, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_10 :
    m9t07p_00aaa_evBoxOk 26 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_11 :
    m9t07p_00aaa_evBoxOk 26 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_12 :
    m9t07p_00aaa_evBoxOk 26 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_13 :
    m9t07p_00aaa_evBoxOk 26 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_14 :
    m9t07p_00aaa_evBoxOk 26 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_15 :
    m9t07p_00aaa_evBoxOk 26 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_16 :
    m9t07p_00aaa_evBoxOk 26 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_17 :
    m9t07p_00aaa_evBoxOk 26 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_18 :
    m9t07p_00aaa_evBoxOk 26 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_19 :
    m9t07p_00aaa_evBoxOk 26 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_20 :
    m9t07p_00aaa_evBoxOk 26 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_21 :
    m9t07p_00aaa_evBoxOk 26 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_22 :
    m9t07p_00aaa_evBoxOk 26 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_23 :
    m9t07p_00aaa_evBoxOk 26 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_24 :
    m9t07p_00aaa_evBoxOk 26 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      26 48 1 27 1 m9t07p_00aaa_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev26_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev28_0 :
    m9t07p_00aaa_evBoxOk 28 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_1 :
    m9t07p_00aaa_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_2 :
    m9t07p_00aaa_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_3 :
    m9t07p_00aaa_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_4 :
    m9t07p_00aaa_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_5 :
    m9t07p_00aaa_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_6 :
    m9t07p_00aaa_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_7 :
    m9t07p_00aaa_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_8 :
    m9t07p_00aaa_evBoxOk 28 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_9 :
    m9t07p_00aaa_evBoxOk 28 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_10 :
    m9t07p_00aaa_evBoxOk 28 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_11 :
    m9t07p_00aaa_evBoxOk 28 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_12 :
    m9t07p_00aaa_evBoxOk 28 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_13 :
    m9t07p_00aaa_evBoxOk 28 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_14 :
    m9t07p_00aaa_evBoxOk 28 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_15 :
    m9t07p_00aaa_evBoxOk 28 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_16 :
    m9t07p_00aaa_evBoxOk 28 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_17 :
    m9t07p_00aaa_evBoxOk 28 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_18 :
    m9t07p_00aaa_evBoxOk 28 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_19 :
    m9t07p_00aaa_evBoxOk 28 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_20 :
    m9t07p_00aaa_evBoxOk 28 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_21 :
    m9t07p_00aaa_evBoxOk 28 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_22 :
    m9t07p_00aaa_evBoxOk 28 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      28 48 1 29 1 m9t07p_00aaa_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev28_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev30_0 :
    m9t07p_00aaa_evBoxOk 30 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_1 :
    m9t07p_00aaa_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_2 :
    m9t07p_00aaa_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_3 :
    m9t07p_00aaa_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_4 :
    m9t07p_00aaa_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_5 :
    m9t07p_00aaa_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_6 :
    m9t07p_00aaa_evBoxOk 30 ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_7 :
    m9t07p_00aaa_evBoxOk 30 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_8 :
    m9t07p_00aaa_evBoxOk 30 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_9 :
    m9t07p_00aaa_evBoxOk 30 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_10 :
    m9t07p_00aaa_evBoxOk 30 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_11 :
    m9t07p_00aaa_evBoxOk 30 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_12 :
    m9t07p_00aaa_evBoxOk 30 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_13 :
    m9t07p_00aaa_evBoxOk 30 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_14 :
    m9t07p_00aaa_evBoxOk 30 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_15 :
    m9t07p_00aaa_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_16 :
    m9t07p_00aaa_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_17 :
    m9t07p_00aaa_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_18 :
    m9t07p_00aaa_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_19 :
    m9t07p_00aaa_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      30 48 1 31 1 m9t07p_00aaa_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev30_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev32_0 :
    m9t07p_00aaa_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_1 :
    m9t07p_00aaa_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_2 :
    m9t07p_00aaa_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_3 :
    m9t07p_00aaa_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_4 :
    m9t07p_00aaa_evBoxOk 32 ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_5 :
    m9t07p_00aaa_evBoxOk 32 ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_6 :
    m9t07p_00aaa_evBoxOk 32 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_7 :
    m9t07p_00aaa_evBoxOk 32 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_8 :
    m9t07p_00aaa_evBoxOk 32 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_9 :
    m9t07p_00aaa_evBoxOk 32 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_10 :
    m9t07p_00aaa_evBoxOk 32 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_11 :
    m9t07p_00aaa_evBoxOk 32 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_12 :
    m9t07p_00aaa_evBoxOk 32 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_13 :
    m9t07p_00aaa_evBoxOk 32 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_14 :
    m9t07p_00aaa_evBoxOk 32 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_15 :
    m9t07p_00aaa_evBoxOk 32 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_16 :
    m9t07p_00aaa_evBoxOk 32 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      32 48 1 33 1 m9t07p_00aaa_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev32_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev34_0 :
    m9t07p_00aaa_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_1 :
    m9t07p_00aaa_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_2 :
    m9t07p_00aaa_evBoxOk 34 ⟨36, 37, 1, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_3 :
    m9t07p_00aaa_evBoxOk 34 ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_4 :
    m9t07p_00aaa_evBoxOk 34 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_5 :
    m9t07p_00aaa_evBoxOk 34 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_6 :
    m9t07p_00aaa_evBoxOk 34 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_7 :
    m9t07p_00aaa_evBoxOk 34 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_8 :
    m9t07p_00aaa_evBoxOk 34 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_9 :
    m9t07p_00aaa_evBoxOk 34 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_10 :
    m9t07p_00aaa_evBoxOk 34 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_11 :
    m9t07p_00aaa_evBoxOk 34 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_12 :
    m9t07p_00aaa_evBoxOk 34 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_13 :
    m9t07p_00aaa_evBoxOk 34 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      34 48 1 35 1 m9t07p_00aaa_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev34_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev36_0 :
    m9t07p_00aaa_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_1 :
    m9t07p_00aaa_evBoxOk 36 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_2 :
    m9t07p_00aaa_evBoxOk 36 ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_3 :
    m9t07p_00aaa_evBoxOk 36 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_4 :
    m9t07p_00aaa_evBoxOk 36 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_5 :
    m9t07p_00aaa_evBoxOk 36 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_6 :
    m9t07p_00aaa_evBoxOk 36 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_7 :
    m9t07p_00aaa_evBoxOk 36 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_8 :
    m9t07p_00aaa_evBoxOk 36 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_9 :
    m9t07p_00aaa_evBoxOk 36 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_10 :
    m9t07p_00aaa_evBoxOk 36 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      36 48 1 37 1 m9t07p_00aaa_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev36_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev38_0 :
    m9t07p_00aaa_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_1 :
    m9t07p_00aaa_evBoxOk 38 ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_2 :
    m9t07p_00aaa_evBoxOk 38 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_3 :
    m9t07p_00aaa_evBoxOk 38 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_4 :
    m9t07p_00aaa_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_5 :
    m9t07p_00aaa_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_6 :
    m9t07p_00aaa_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_7 :
    m9t07p_00aaa_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_8 :
    m9t07p_00aaa_evBoxOk 38 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      38 48 1 39 1 m9t07p_00aaa_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev40_0 :
    m9t07p_00aaa_evBoxOk 40 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_1 :
    m9t07p_00aaa_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_2 :
    m9t07p_00aaa_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_3 :
    m9t07p_00aaa_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_4 :
    m9t07p_00aaa_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_5 :
    m9t07p_00aaa_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_6 :
    m9t07p_00aaa_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      40 48 1 41 1 m9t07p_00aaa_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev42_0 :
    m9t07p_00aaa_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev42_1 :
    m9t07p_00aaa_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev42_2 :
    m9t07p_00aaa_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev42_3 :
    m9t07p_00aaa_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev42_4 :
    m9t07p_00aaa_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      42 48 1 43 1 m9t07p_00aaa_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev44_0 :
    m9t07p_00aaa_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev44_1 :
    m9t07p_00aaa_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev44_2 :
    m9t07p_00aaa_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      44 48 1 45 1 m9t07p_00aaa_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_ev46_0 :
    m9t07p_00aaa_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      m9t07p_00aaa_hsI m9t07p_00aaa_hσI m9t07p_00aaa_heI
      46 48 1 47 1 m9t07p_00aaa_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9t07p_00aaa_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_m11 m9t07p_00aaa_m12 m9t07p_00aaa_m22
      m9t07p_00aaa_m11Col m9t07p_00aaa_m12Col m9t07p_00aaa_m22Col
      2060 2061 5586 5587 4000
      48 1 m9t07p_00aaa_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9t07p_00aaa_ev0_ok
  | 1 => exact m9t07p_00aaa_ev2_ok
  | 2 => exact m9t07p_00aaa_ev4_ok
  | 3 => exact m9t07p_00aaa_ev6_ok
  | 4 => exact m9t07p_00aaa_ev8_ok
  | 5 => exact m9t07p_00aaa_ev10_ok
  | 6 => exact m9t07p_00aaa_ev12_ok
  | 7 => exact m9t07p_00aaa_ev14_ok
  | 8 => exact m9t07p_00aaa_ev16_ok
  | 9 => exact m9t07p_00aaa_ev18_ok
  | 10 => exact m9t07p_00aaa_ev20_ok
  | 11 => exact m9t07p_00aaa_ev22_ok
  | 12 => exact m9t07p_00aaa_ev24_ok
  | 13 => exact m9t07p_00aaa_ev26_ok
  | 14 => exact m9t07p_00aaa_ev28_ok
  | 15 => exact m9t07p_00aaa_ev30_ok
  | 16 => exact m9t07p_00aaa_ev32_ok
  | 17 => exact m9t07p_00aaa_ev34_ok
  | 18 => exact m9t07p_00aaa_ev36_ok
  | 19 => exact m9t07p_00aaa_ev38_ok
  | 20 => exact m9t07p_00aaa_ev40_ok
  | 21 => exact m9t07p_00aaa_ev42_ok
  | 22 => exact m9t07p_00aaa_ev44_ok
  | 23 => exact m9t07p_00aaa_ev46_ok
  | _ + 24 => simp [m9t07p_00aaa_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
