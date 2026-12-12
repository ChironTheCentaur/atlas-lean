/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500abEven8

/-!
# Mixed Even (Final) for `[0.51525,0.5155]x[1.392,1.3925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..46]` for `m9t05_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00ab_ev24_0 :
    m9t05_00ab_evBoxOk 24 ⟨100, 101, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_1 :
    m9t05_00ab_evBoxOk 24 ⟨101, 103, 4, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_2 :
    m9t05_00ab_evBoxOk 24 ⟨103, 105, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_3 :
    m9t05_00ab_evBoxOk 24 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_4 :
    m9t05_00ab_evBoxOk 24 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_5 :
    m9t05_00ab_evBoxOk 24 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_6 :
    m9t05_00ab_evBoxOk 24 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_7 :
    m9t05_00ab_evBoxOk 24 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_8 :
    m9t05_00ab_evBoxOk 24 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_9 :
    m9t05_00ab_evBoxOk 24 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_10 :
    m9t05_00ab_evBoxOk 24 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_11 :
    m9t05_00ab_evBoxOk 24 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_12 :
    m9t05_00ab_evBoxOk 24 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_13 :
    m9t05_00ab_evBoxOk 24 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_14 :
    m9t05_00ab_evBoxOk 24 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_15 :
    m9t05_00ab_evBoxOk 24 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_16 :
    m9t05_00ab_evBoxOk 24 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_17 :
    m9t05_00ab_evBoxOk 24 ⟨133, 137, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_18 :
    m9t05_00ab_evBoxOk 24 ⟨137, 141, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_19 :
    m9t05_00ab_evBoxOk 24 ⟨141, 145, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_20 :
    m9t05_00ab_evBoxOk 24 ⟨145, 149, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_21 :
    m9t05_00ab_evBoxOk 24 ⟨149, 153, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_22 :
    m9t05_00ab_evBoxOk 24 ⟨153, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_23 :
    m9t05_00ab_evBoxOk 24 ⟨157, 161, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_24 :
    m9t05_00ab_evBoxOk 24 ⟨161, 165, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_25 :
    m9t05_00ab_evBoxOk 24 ⟨165, 169, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_26 :
    m9t05_00ab_evBoxOk 24 ⟨169, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_27 :
    m9t05_00ab_evBoxOk 24 ⟨173, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_28 :
    m9t05_00ab_evBoxOk 24 ⟨177, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_29 :
    m9t05_00ab_evBoxOk 24 ⟨181, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_30 :
    m9t05_00ab_evBoxOk 24 ⟨370, 377, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_31 :
    m9t05_00ab_evBoxOk 24 ⟨377, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      24 48 1 25 1 m9t05_00ab_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev24_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev26_0 :
    m9t05_00ab_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_1 :
    m9t05_00ab_evBoxOk 26 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_2 :
    m9t05_00ab_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_3 :
    m9t05_00ab_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_4 :
    m9t05_00ab_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_5 :
    m9t05_00ab_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_6 :
    m9t05_00ab_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_7 :
    m9t05_00ab_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_8 :
    m9t05_00ab_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_9 :
    m9t05_00ab_evBoxOk 26 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_10 :
    m9t05_00ab_evBoxOk 26 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_11 :
    m9t05_00ab_evBoxOk 26 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_12 :
    m9t05_00ab_evBoxOk 26 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_13 :
    m9t05_00ab_evBoxOk 26 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_14 :
    m9t05_00ab_evBoxOk 26 ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_15 :
    m9t05_00ab_evBoxOk 26 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_16 :
    m9t05_00ab_evBoxOk 26 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_17 :
    m9t05_00ab_evBoxOk 26 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_18 :
    m9t05_00ab_evBoxOk 26 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_19 :
    m9t05_00ab_evBoxOk 26 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_20 :
    m9t05_00ab_evBoxOk 26 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_21 :
    m9t05_00ab_evBoxOk 26 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_22 :
    m9t05_00ab_evBoxOk 26 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_23 :
    m9t05_00ab_evBoxOk 26 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_24 :
    m9t05_00ab_evBoxOk 26 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_25 :
    m9t05_00ab_evBoxOk 26 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_26 :
    m9t05_00ab_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      26 48 1 27 1 m9t05_00ab_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev26_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev28_0 :
    m9t05_00ab_evBoxOk 28 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_1 :
    m9t05_00ab_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_2 :
    m9t05_00ab_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_3 :
    m9t05_00ab_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_4 :
    m9t05_00ab_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_5 :
    m9t05_00ab_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_6 :
    m9t05_00ab_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_7 :
    m9t05_00ab_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_8 :
    m9t05_00ab_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_9 :
    m9t05_00ab_evBoxOk 28 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_10 :
    m9t05_00ab_evBoxOk 28 ⟨69, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_11 :
    m9t05_00ab_evBoxOk 28 ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_12 :
    m9t05_00ab_evBoxOk 28 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_13 :
    m9t05_00ab_evBoxOk 28 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_14 :
    m9t05_00ab_evBoxOk 28 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_15 :
    m9t05_00ab_evBoxOk 28 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_16 :
    m9t05_00ab_evBoxOk 28 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_17 :
    m9t05_00ab_evBoxOk 28 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_18 :
    m9t05_00ab_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_19 :
    m9t05_00ab_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_20 :
    m9t05_00ab_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_21 :
    m9t05_00ab_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_22 :
    m9t05_00ab_evBoxOk 28 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_23 :
    m9t05_00ab_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      28 48 1 29 1 m9t05_00ab_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev28_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev30_0 :
    m9t05_00ab_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_1 :
    m9t05_00ab_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_2 :
    m9t05_00ab_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_3 :
    m9t05_00ab_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_4 :
    m9t05_00ab_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_5 :
    m9t05_00ab_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_6 :
    m9t05_00ab_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_7 :
    m9t05_00ab_evBoxOk 30 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_8 :
    m9t05_00ab_evBoxOk 30 ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_9 :
    m9t05_00ab_evBoxOk 30 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_10 :
    m9t05_00ab_evBoxOk 30 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_11 :
    m9t05_00ab_evBoxOk 30 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_12 :
    m9t05_00ab_evBoxOk 30 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_13 :
    m9t05_00ab_evBoxOk 30 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_14 :
    m9t05_00ab_evBoxOk 30 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_15 :
    m9t05_00ab_evBoxOk 30 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_16 :
    m9t05_00ab_evBoxOk 30 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_17 :
    m9t05_00ab_evBoxOk 30 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_18 :
    m9t05_00ab_evBoxOk 30 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_19 :
    m9t05_00ab_evBoxOk 30 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_20 :
    m9t05_00ab_evBoxOk 30 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      30 48 1 31 1 m9t05_00ab_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev30_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev32_0 :
    m9t05_00ab_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_1 :
    m9t05_00ab_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_2 :
    m9t05_00ab_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_3 :
    m9t05_00ab_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_4 :
    m9t05_00ab_evBoxOk 32 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_5 :
    m9t05_00ab_evBoxOk 32 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_6 :
    m9t05_00ab_evBoxOk 32 ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_7 :
    m9t05_00ab_evBoxOk 32 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_8 :
    m9t05_00ab_evBoxOk 32 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_9 :
    m9t05_00ab_evBoxOk 32 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_10 :
    m9t05_00ab_evBoxOk 32 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_11 :
    m9t05_00ab_evBoxOk 32 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_12 :
    m9t05_00ab_evBoxOk 32 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_13 :
    m9t05_00ab_evBoxOk 32 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_14 :
    m9t05_00ab_evBoxOk 32 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_15 :
    m9t05_00ab_evBoxOk 32 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_16 :
    m9t05_00ab_evBoxOk 32 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_17 :
    m9t05_00ab_evBoxOk 32 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      32 48 1 33 1 m9t05_00ab_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev32_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev34_0 :
    m9t05_00ab_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_1 :
    m9t05_00ab_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_2 :
    m9t05_00ab_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_3 :
    m9t05_00ab_evBoxOk 34 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_4 :
    m9t05_00ab_evBoxOk 34 ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_5 :
    m9t05_00ab_evBoxOk 34 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_6 :
    m9t05_00ab_evBoxOk 34 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_7 :
    m9t05_00ab_evBoxOk 34 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_8 :
    m9t05_00ab_evBoxOk 34 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_9 :
    m9t05_00ab_evBoxOk 34 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_10 :
    m9t05_00ab_evBoxOk 34 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_11 :
    m9t05_00ab_evBoxOk 34 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_12 :
    m9t05_00ab_evBoxOk 34 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_13 :
    m9t05_00ab_evBoxOk 34 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_14 :
    m9t05_00ab_evBoxOk 34 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      34 48 1 35 1 m9t05_00ab_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev34_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev36_0 :
    m9t05_00ab_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_1 :
    m9t05_00ab_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_2 :
    m9t05_00ab_evBoxOk 36 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_3 :
    m9t05_00ab_evBoxOk 36 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_4 :
    m9t05_00ab_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_5 :
    m9t05_00ab_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_6 :
    m9t05_00ab_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_7 :
    m9t05_00ab_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_8 :
    m9t05_00ab_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_9 :
    m9t05_00ab_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_10 :
    m9t05_00ab_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_11 :
    m9t05_00ab_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      36 48 1 37 1 m9t05_00ab_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev38_0 :
    m9t05_00ab_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_1 :
    m9t05_00ab_evBoxOk 38 ⟨79, 81, 2, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_2 :
    m9t05_00ab_evBoxOk 38 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_3 :
    m9t05_00ab_evBoxOk 38 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_4 :
    m9t05_00ab_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_5 :
    m9t05_00ab_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_6 :
    m9t05_00ab_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_7 :
    m9t05_00ab_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_8 :
    m9t05_00ab_evBoxOk 38 ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      38 48 1 39 1 m9t05_00ab_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev40_0 :
    m9t05_00ab_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_1 :
    m9t05_00ab_evBoxOk 40 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_2 :
    m9t05_00ab_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_3 :
    m9t05_00ab_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_4 :
    m9t05_00ab_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_5 :
    m9t05_00ab_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_6 :
    m9t05_00ab_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_7 :
    m9t05_00ab_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      40 48 1 41 1 m9t05_00ab_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev42_0 :
    m9t05_00ab_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev42_1 :
    m9t05_00ab_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev42_2 :
    m9t05_00ab_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev42_3 :
    m9t05_00ab_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev42_4 :
    m9t05_00ab_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      42 48 1 43 1 m9t05_00ab_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev44_0 :
    m9t05_00ab_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev44_1 :
    m9t05_00ab_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev44_2 :
    m9t05_00ab_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      44 48 1 45 1 m9t05_00ab_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t05_00ab_ev46_0 :
    m9t05_00ab_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_00ab_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      m9t05_00ab_hsI m9t05_00ab_hσI m9t05_00ab_heI
      46 48 1 47 1 m9t05_00ab_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_00ab_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9t05_00ab_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9t05_00ab_m11 m9t05_00ab_m12 m9t05_00ab_m22
      m9t05_00ab_m11Col m9t05_00ab_m12Col m9t05_00ab_m22Col
      2061 2062 5568 5570 4000
      48 1 m9t05_00ab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9t05_00ab_ev0_ok
  | 1 => exact m9t05_00ab_ev2_ok
  | 2 => exact m9t05_00ab_ev4_ok
  | 3 => exact m9t05_00ab_ev6_ok
  | 4 => exact m9t05_00ab_ev8_ok
  | 5 => exact m9t05_00ab_ev10_ok
  | 6 => exact m9t05_00ab_ev12_ok
  | 7 => exact m9t05_00ab_ev14_ok
  | 8 => exact m9t05_00ab_ev16_ok
  | 9 => exact m9t05_00ab_ev18_ok
  | 10 => exact m9t05_00ab_ev20_ok
  | 11 => exact m9t05_00ab_ev22_ok
  | 12 => exact m9t05_00ab_ev24_ok
  | 13 => exact m9t05_00ab_ev26_ok
  | 14 => exact m9t05_00ab_ev28_ok
  | 15 => exact m9t05_00ab_ev30_ok
  | 16 => exact m9t05_00ab_ev32_ok
  | 17 => exact m9t05_00ab_ev34_ok
  | 18 => exact m9t05_00ab_ev36_ok
  | 19 => exact m9t05_00ab_ev38_ok
  | 20 => exact m9t05_00ab_ev40_ok
  | 21 => exact m9t05_00ab_ev42_ok
  | 22 => exact m9t05_00ab_ev44_ok
  | 23 => exact m9t05_00ab_ev46_ok
  | _ + 24 => simp [m9t05_00ab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
