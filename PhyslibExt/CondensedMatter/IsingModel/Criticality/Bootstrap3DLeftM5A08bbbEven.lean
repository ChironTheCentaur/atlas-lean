/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbEven6

/-!
# Mixed Even (Final) for `[0.50975,0.5105]x[1.2375,1.24]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..38]` for `m5a_08bbb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbb_ev22_0 :
    m5a_08bbb_evBoxOk 22 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_1 :
    m5a_08bbb_evBoxOk 22 ⟨47, 48, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_2 :
    m5a_08bbb_evBoxOk 22 ⟨48, 49, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_3 :
    m5a_08bbb_evBoxOk 22 ⟨49, 50, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_4 :
    m5a_08bbb_evBoxOk 22 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_5 :
    m5a_08bbb_evBoxOk 22 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_6 :
    m5a_08bbb_evBoxOk 22 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_7 :
    m5a_08bbb_evBoxOk 22 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_8 :
    m5a_08bbb_evBoxOk 22 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_9 :
    m5a_08bbb_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_10 :
    m5a_08bbb_evBoxOk 22 ⟨56, 57, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_11 :
    m5a_08bbb_evBoxOk 22 ⟨57, 58, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_12 :
    m5a_08bbb_evBoxOk 22 ⟨58, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_13 :
    m5a_08bbb_evBoxOk 22 ⟨59, 60, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_14 :
    m5a_08bbb_evBoxOk 22 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_15 :
    m5a_08bbb_evBoxOk 22 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_16 :
    m5a_08bbb_evBoxOk 22 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_17 :
    m5a_08bbb_evBoxOk 22 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_18 :
    m5a_08bbb_evBoxOk 22 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_19 :
    m5a_08bbb_evBoxOk 22 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_20 :
    m5a_08bbb_evBoxOk 22 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_21 :
    m5a_08bbb_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_22 :
    m5a_08bbb_evBoxOk 22 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_23 :
    m5a_08bbb_evBoxOk 22 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      22 40 1 23 1 m5a_08bbb_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev22_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev24_0 :
    m5a_08bbb_evBoxOk 24 ⟨50, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_1 :
    m5a_08bbb_evBoxOk 24 ⟨51, 53, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_2 :
    m5a_08bbb_evBoxOk 24 ⟨53, 54, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_3 :
    m5a_08bbb_evBoxOk 24 ⟨54, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_4 :
    m5a_08bbb_evBoxOk 24 ⟨55, 56, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_5 :
    m5a_08bbb_evBoxOk 24 ⟨56, 57, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_6 :
    m5a_08bbb_evBoxOk 24 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_7 :
    m5a_08bbb_evBoxOk 24 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_8 :
    m5a_08bbb_evBoxOk 24 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_9 :
    m5a_08bbb_evBoxOk 24 ⟨60, 61, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_10 :
    m5a_08bbb_evBoxOk 24 ⟨61, 62, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_11 :
    m5a_08bbb_evBoxOk 24 ⟨62, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_12 :
    m5a_08bbb_evBoxOk 24 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_13 :
    m5a_08bbb_evBoxOk 24 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_14 :
    m5a_08bbb_evBoxOk 24 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_15 :
    m5a_08bbb_evBoxOk 24 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_16 :
    m5a_08bbb_evBoxOk 24 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_17 :
    m5a_08bbb_evBoxOk 24 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_18 :
    m5a_08bbb_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_19 :
    m5a_08bbb_evBoxOk 24 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      24 40 1 25 1 m5a_08bbb_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev24_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev26_0 :
    m5a_08bbb_evBoxOk 26 ⟨27, 28, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_1 :
    m5a_08bbb_evBoxOk 26 ⟨28, 29, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_2 :
    m5a_08bbb_evBoxOk 26 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_3 :
    m5a_08bbb_evBoxOk 26 ⟨60, 61, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_4 :
    m5a_08bbb_evBoxOk 26 ⟨61, 62, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_5 :
    m5a_08bbb_evBoxOk 26 ⟨62, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_6 :
    m5a_08bbb_evBoxOk 26 ⟨63, 64, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_7 :
    m5a_08bbb_evBoxOk 26 ⟨64, 65, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_8 :
    m5a_08bbb_evBoxOk 26 ⟨65, 66, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_9 :
    m5a_08bbb_evBoxOk 26 ⟨66, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_10 :
    m5a_08bbb_evBoxOk 26 ⟨67, 69, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_11 :
    m5a_08bbb_evBoxOk 26 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_12 :
    m5a_08bbb_evBoxOk 26 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_13 :
    m5a_08bbb_evBoxOk 26 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_14 :
    m5a_08bbb_evBoxOk 26 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_15 :
    m5a_08bbb_evBoxOk 26 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      26 40 1 27 1 m5a_08bbb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev26_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev28_0 :
    m5a_08bbb_evBoxOk 28 ⟨29, 30, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_1 :
    m5a_08bbb_evBoxOk 28 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_2 :
    m5a_08bbb_evBoxOk 28 ⟨31, 32, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_3 :
    m5a_08bbb_evBoxOk 28 ⟨32, 33, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_4 :
    m5a_08bbb_evBoxOk 28 ⟨66, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_5 :
    m5a_08bbb_evBoxOk 28 ⟨67, 68, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_6 :
    m5a_08bbb_evBoxOk 28 ⟨68, 69, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_7 :
    m5a_08bbb_evBoxOk 28 ⟨69, 70, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_8 :
    m5a_08bbb_evBoxOk 28 ⟨70, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_9 :
    m5a_08bbb_evBoxOk 28 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_10 :
    m5a_08bbb_evBoxOk 28 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_11 :
    m5a_08bbb_evBoxOk 28 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_12 :
    m5a_08bbb_evBoxOk 28 ⟨154, 157, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_13 :
    m5a_08bbb_evBoxOk 28 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      28 40 1 29 1 m5a_08bbb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev28_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev30_0 :
    m5a_08bbb_evBoxOk 30 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_1 :
    m5a_08bbb_evBoxOk 30 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_2 :
    m5a_08bbb_evBoxOk 30 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_3 :
    m5a_08bbb_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_4 :
    m5a_08bbb_evBoxOk 30 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_5 :
    m5a_08bbb_evBoxOk 30 ⟨72, 73, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_6 :
    m5a_08bbb_evBoxOk 30 ⟨73, 74, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_7 :
    m5a_08bbb_evBoxOk 30 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_8 :
    m5a_08bbb_evBoxOk 30 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_9 :
    m5a_08bbb_evBoxOk 30 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      30 40 1 31 1 m5a_08bbb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev30_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev32_0 :
    m5a_08bbb_evBoxOk 32 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_1 :
    m5a_08bbb_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_2 :
    m5a_08bbb_evBoxOk 32 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_3 :
    m5a_08bbb_evBoxOk 32 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_4 :
    m5a_08bbb_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_5 :
    m5a_08bbb_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_6 :
    m5a_08bbb_evBoxOk 32 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      32 40 1 33 1 m5a_08bbb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev34_0 :
    m5a_08bbb_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev34_1 :
    m5a_08bbb_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev34_2 :
    m5a_08bbb_evBoxOk 34 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev34_3 :
    m5a_08bbb_evBoxOk 34 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev34_4 :
    m5a_08bbb_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      34 40 1 35 1 m5a_08bbb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev36_0 :
    m5a_08bbb_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev36_1 :
    m5a_08bbb_evBoxOk 36 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev36_2 :
    m5a_08bbb_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      36 40 1 37 1 m5a_08bbb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_ev38_0 :
    m5a_08bbb_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      m5a_08bbb_hsI m5a_08bbb_hσI m5a_08bbb_heI
      38 40 1 39 1 m5a_08bbb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m5a_08bbb_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_m11 m5a_08bbb_m12 m5a_08bbb_m22
      m5a_08bbb_m11Col m5a_08bbb_m12Col m5a_08bbb_m22Col
      2039 2042 4950 4960 4000
      40 1 m5a_08bbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m5a_08bbb_ev0_ok
  | 1 => exact m5a_08bbb_ev2_ok
  | 2 => exact m5a_08bbb_ev4_ok
  | 3 => exact m5a_08bbb_ev6_ok
  | 4 => exact m5a_08bbb_ev8_ok
  | 5 => exact m5a_08bbb_ev10_ok
  | 6 => exact m5a_08bbb_ev12_ok
  | 7 => exact m5a_08bbb_ev14_ok
  | 8 => exact m5a_08bbb_ev16_ok
  | 9 => exact m5a_08bbb_ev18_ok
  | 10 => exact m5a_08bbb_ev20_ok
  | 11 => exact m5a_08bbb_ev22_ok
  | 12 => exact m5a_08bbb_ev24_ok
  | 13 => exact m5a_08bbb_ev26_ok
  | 14 => exact m5a_08bbb_ev28_ok
  | 15 => exact m5a_08bbb_ev30_ok
  | 16 => exact m5a_08bbb_ev32_ok
  | 17 => exact m5a_08bbb_ev34_ok
  | 18 => exact m5a_08bbb_ev36_ok
  | 19 => exact m5a_08bbb_ev38_ok
  | _ + 20 => simp [m5a_08bbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
