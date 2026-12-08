/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bEven8

/-!
# Mixed Even Continuum (Final) for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..38]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_ev22_0 :
    lm1CapSl3b_evBoxOk 22 ⟨23, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_1 :
    lm1CapSl3b_evBoxOk 22 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_2 :
    lm1CapSl3b_evBoxOk 22 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_3 :
    lm1CapSl3b_evBoxOk 22 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_4 :
    lm1CapSl3b_evBoxOk 22 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_5 :
    lm1CapSl3b_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_6 :
    lm1CapSl3b_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_7 :
    lm1CapSl3b_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_8 :
    lm1CapSl3b_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_9 :
    lm1CapSl3b_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_10 :
    lm1CapSl3b_evBoxOk 22 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_11 :
    lm1CapSl3b_evBoxOk 22 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_12 :
    lm1CapSl3b_evBoxOk 22 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_13 :
    lm1CapSl3b_evBoxOk 22 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_14 :
    lm1CapSl3b_evBoxOk 22 ⟨65, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_15 :
    lm1CapSl3b_evBoxOk 22 ⟨67, 69, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_16 :
    lm1CapSl3b_evBoxOk 22 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_17 :
    lm1CapSl3b_evBoxOk 22 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_18 :
    lm1CapSl3b_evBoxOk 22 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_19 :
    lm1CapSl3b_evBoxOk 22 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_20 :
    lm1CapSl3b_evBoxOk 22 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      22 40 1 23 1 lm1CapSl3b_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev22_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev24_0 :
    lm1CapSl3b_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_1 :
    lm1CapSl3b_evBoxOk 24 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_2 :
    lm1CapSl3b_evBoxOk 24 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_3 :
    lm1CapSl3b_evBoxOk 24 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_4 :
    lm1CapSl3b_evBoxOk 24 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_5 :
    lm1CapSl3b_evBoxOk 24 ⟨30, 31, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_6 :
    lm1CapSl3b_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_7 :
    lm1CapSl3b_evBoxOk 24 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_8 :
    lm1CapSl3b_evBoxOk 24 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_9 :
    lm1CapSl3b_evBoxOk 24 ⟨65, 67, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_10 :
    lm1CapSl3b_evBoxOk 24 ⟨67, 69, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_11 :
    lm1CapSl3b_evBoxOk 24 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_12 :
    lm1CapSl3b_evBoxOk 24 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_13 :
    lm1CapSl3b_evBoxOk 24 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_14 :
    lm1CapSl3b_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_15 :
    lm1CapSl3b_evBoxOk 24 ⟨77, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      24 40 1 25 1 lm1CapSl3b_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev24_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev26_0 :
    lm1CapSl3b_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_1 :
    lm1CapSl3b_evBoxOk 26 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_2 :
    lm1CapSl3b_evBoxOk 26 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_3 :
    lm1CapSl3b_evBoxOk 26 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_4 :
    lm1CapSl3b_evBoxOk 26 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_5 :
    lm1CapSl3b_evBoxOk 26 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_6 :
    lm1CapSl3b_evBoxOk 26 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_7 :
    lm1CapSl3b_evBoxOk 26 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_8 :
    lm1CapSl3b_evBoxOk 26 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_9 :
    lm1CapSl3b_evBoxOk 26 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_10 :
    lm1CapSl3b_evBoxOk 26 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_11 :
    lm1CapSl3b_evBoxOk 26 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_12 :
    lm1CapSl3b_evBoxOk 26 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      26 40 1 27 1 lm1CapSl3b_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev26_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev28_0 :
    lm1CapSl3b_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_1 :
    lm1CapSl3b_evBoxOk 28 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_2 :
    lm1CapSl3b_evBoxOk 28 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_3 :
    lm1CapSl3b_evBoxOk 28 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_4 :
    lm1CapSl3b_evBoxOk 28 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_5 :
    lm1CapSl3b_evBoxOk 28 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_6 :
    lm1CapSl3b_evBoxOk 28 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_7 :
    lm1CapSl3b_evBoxOk 28 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_8 :
    lm1CapSl3b_evBoxOk 28 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_9 :
    lm1CapSl3b_evBoxOk 28 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_10 :
    lm1CapSl3b_evBoxOk 28 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      28 40 1 29 1 lm1CapSl3b_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev28_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev30_0 :
    lm1CapSl3b_evBoxOk 30 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_1 :
    lm1CapSl3b_evBoxOk 30 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_2 :
    lm1CapSl3b_evBoxOk 30 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_3 :
    lm1CapSl3b_evBoxOk 30 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_4 :
    lm1CapSl3b_evBoxOk 30 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_5 :
    lm1CapSl3b_evBoxOk 30 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_6 :
    lm1CapSl3b_evBoxOk 30 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_7 :
    lm1CapSl3b_evBoxOk 30 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_8 :
    lm1CapSl3b_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      30 40 1 31 1 lm1CapSl3b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev30_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev32_0 :
    lm1CapSl3b_evBoxOk 32 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_1 :
    lm1CapSl3b_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_2 :
    lm1CapSl3b_evBoxOk 32 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_3 :
    lm1CapSl3b_evBoxOk 32 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_4 :
    lm1CapSl3b_evBoxOk 32 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_5 :
    lm1CapSl3b_evBoxOk 32 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_6 :
    lm1CapSl3b_evBoxOk 32 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      32 40 1 33 1 lm1CapSl3b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev34_0 :
    lm1CapSl3b_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev34_1 :
    lm1CapSl3b_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev34_2 :
    lm1CapSl3b_evBoxOk 34 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev34_3 :
    lm1CapSl3b_evBoxOk 34 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev34_4 :
    lm1CapSl3b_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      34 40 1 35 1 lm1CapSl3b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev36_0 :
    lm1CapSl3b_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev36_1 :
    lm1CapSl3b_evBoxOk 36 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      36 40 1 37 1 lm1CapSl3b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl3b_ev38_0 :
    lm1CapSl3b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      38 40 1 39 1 lm1CapSl3b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1CapSl3b_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      32117 32120 73280 73600 64000
      40 1 lm1CapSl3b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1CapSl3b_ev0_ok
  | 1 => exact lm1CapSl3b_ev2_ok
  | 2 => exact lm1CapSl3b_ev4_ok
  | 3 => exact lm1CapSl3b_ev6_ok
  | 4 => exact lm1CapSl3b_ev8_ok
  | 5 => exact lm1CapSl3b_ev10_ok
  | 6 => exact lm1CapSl3b_ev12_ok
  | 7 => exact lm1CapSl3b_ev14_ok
  | 8 => exact lm1CapSl3b_ev16_ok
  | 9 => exact lm1CapSl3b_ev18_ok
  | 10 => exact lm1CapSl3b_ev20_ok
  | 11 => exact lm1CapSl3b_ev22_ok
  | 12 => exact lm1CapSl3b_ev24_ok
  | 13 => exact lm1CapSl3b_ev26_ok
  | 14 => exact lm1CapSl3b_ev28_ok
  | 15 => exact lm1CapSl3b_ev30_ok
  | 16 => exact lm1CapSl3b_ev32_ok
  | 17 => exact lm1CapSl3b_ev34_ok
  | 18 => exact lm1CapSl3b_ev36_ok
  | 19 => exact lm1CapSl3b_ev38_ok
  | _ + 20 => simp [lm1CapSl3b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
