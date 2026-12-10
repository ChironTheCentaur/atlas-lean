/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P100Core

/-!
# Mixed Even Chunk 11 for `[0.517,0.5177]x[1.3935,1.394]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..30]` for `b6p1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_00_ev24_0 :
    b6p1_00_evBoxOk 24 ⟨50, 51, 2, 12, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_1 :
    b6p1_00_evBoxOk 24 ⟨51, 52, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_2 :
    b6p1_00_evBoxOk 24 ⟨52, 53, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_3 :
    b6p1_00_evBoxOk 24 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_4 :
    b6p1_00_evBoxOk 24 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_5 :
    b6p1_00_evBoxOk 24 ⟨55, 56, 2, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_6 :
    b6p1_00_evBoxOk 24 ⟨56, 57, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_7 :
    b6p1_00_evBoxOk 24 ⟨57, 58, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_8 :
    b6p1_00_evBoxOk 24 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_9 :
    b6p1_00_evBoxOk 24 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_10 :
    b6p1_00_evBoxOk 24 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_11 :
    b6p1_00_evBoxOk 24 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_12 :
    b6p1_00_evBoxOk 24 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_13 :
    b6p1_00_evBoxOk 24 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_14 :
    b6p1_00_evBoxOk 24 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_15 :
    b6p1_00_evBoxOk 24 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_16 :
    b6p1_00_evBoxOk 24 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_17 :
    b6p1_00_evBoxOk 24 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_18 :
    b6p1_00_evBoxOk 24 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_19 :
    b6p1_00_evBoxOk 24 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_20 :
    b6p1_00_evBoxOk 24 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_21 :
    b6p1_00_evBoxOk 24 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_22 :
    b6p1_00_evBoxOk 24 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_23 :
    b6p1_00_evBoxOk 24 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_24 :
    b6p1_00_evBoxOk 24 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_25 :
    b6p1_00_evBoxOk 24 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_26 :
    b6p1_00_evBoxOk 24 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_27 :
    b6p1_00_evBoxOk 24 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_28 :
    b6p1_00_evBoxOk 24 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_29 :
    b6p1_00_evBoxOk 24 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_30 :
    b6p1_00_evBoxOk 24 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_31 :
    b6p1_00_evBoxOk 24 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_32 :
    b6p1_00_evBoxOk 24 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_33 :
    b6p1_00_evBoxOk 24 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_34 :
    b6p1_00_evBoxOk 24 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_35 :
    b6p1_00_evBoxOk 24 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_36 :
    b6p1_00_evBoxOk 24 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_37 :
    b6p1_00_evBoxOk 24 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev24_38 :
    b6p1_00_evBoxOk 24 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6p1_00_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_m11 b6p1_00_m12 b6p1_00_m22
      b6p1_00_m11Col b6p1_00_m12Col b6p1_00_m22Col
      b6p1_00_hsI b6p1_00_hσI b6p1_00_heI
      24 48 1 25 1 b6p1_00_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev24_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6p1_00_ev26_0 :
    b6p1_00_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_1 :
    b6p1_00_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_2 :
    b6p1_00_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_3 :
    b6p1_00_evBoxOk 26 ⟨57, 58, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_4 :
    b6p1_00_evBoxOk 26 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_5 :
    b6p1_00_evBoxOk 26 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_6 :
    b6p1_00_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_7 :
    b6p1_00_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_8 :
    b6p1_00_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_9 :
    b6p1_00_evBoxOk 26 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_10 :
    b6p1_00_evBoxOk 26 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_11 :
    b6p1_00_evBoxOk 26 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_12 :
    b6p1_00_evBoxOk 26 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_13 :
    b6p1_00_evBoxOk 26 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_14 :
    b6p1_00_evBoxOk 26 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_15 :
    b6p1_00_evBoxOk 26 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_16 :
    b6p1_00_evBoxOk 26 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_17 :
    b6p1_00_evBoxOk 26 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_18 :
    b6p1_00_evBoxOk 26 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_19 :
    b6p1_00_evBoxOk 26 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_20 :
    b6p1_00_evBoxOk 26 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_21 :
    b6p1_00_evBoxOk 26 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_22 :
    b6p1_00_evBoxOk 26 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_23 :
    b6p1_00_evBoxOk 26 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_24 :
    b6p1_00_evBoxOk 26 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_25 :
    b6p1_00_evBoxOk 26 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_26 :
    b6p1_00_evBoxOk 26 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_27 :
    b6p1_00_evBoxOk 26 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_28 :
    b6p1_00_evBoxOk 26 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_29 :
    b6p1_00_evBoxOk 26 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_30 :
    b6p1_00_evBoxOk 26 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev26_31 :
    b6p1_00_evBoxOk 26 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6p1_00_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_m11 b6p1_00_m12 b6p1_00_m22
      b6p1_00_m11Col b6p1_00_m12Col b6p1_00_m22Col
      b6p1_00_hsI b6p1_00_hσI b6p1_00_heI
      26 48 1 27 1 b6p1_00_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev26_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6p1_00_ev28_0 :
    b6p1_00_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_1 :
    b6p1_00_evBoxOk 28 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_2 :
    b6p1_00_evBoxOk 28 ⟨60, 61, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_3 :
    b6p1_00_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_4 :
    b6p1_00_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_5 :
    b6p1_00_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_6 :
    b6p1_00_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_7 :
    b6p1_00_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_8 :
    b6p1_00_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_9 :
    b6p1_00_evBoxOk 28 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_10 :
    b6p1_00_evBoxOk 28 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_11 :
    b6p1_00_evBoxOk 28 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_12 :
    b6p1_00_evBoxOk 28 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_13 :
    b6p1_00_evBoxOk 28 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_14 :
    b6p1_00_evBoxOk 28 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_15 :
    b6p1_00_evBoxOk 28 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_16 :
    b6p1_00_evBoxOk 28 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_17 :
    b6p1_00_evBoxOk 28 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_18 :
    b6p1_00_evBoxOk 28 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_19 :
    b6p1_00_evBoxOk 28 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_20 :
    b6p1_00_evBoxOk 28 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_21 :
    b6p1_00_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_22 :
    b6p1_00_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_23 :
    b6p1_00_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_24 :
    b6p1_00_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_25 :
    b6p1_00_evBoxOk 28 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev28_26 :
    b6p1_00_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6p1_00_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_m11 b6p1_00_m12 b6p1_00_m22
      b6p1_00_m11Col b6p1_00_m12Col b6p1_00_m22Col
      b6p1_00_hsI b6p1_00_hσI b6p1_00_heI
      28 48 1 29 1 b6p1_00_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev28_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6p1_00_ev30_0 :
    b6p1_00_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_1 :
    b6p1_00_evBoxOk 30 ⟨63, 64, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_2 :
    b6p1_00_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_3 :
    b6p1_00_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_4 :
    b6p1_00_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_5 :
    b6p1_00_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_6 :
    b6p1_00_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_7 :
    b6p1_00_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_8 :
    b6p1_00_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_9 :
    b6p1_00_evBoxOk 30 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_10 :
    b6p1_00_evBoxOk 30 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_11 :
    b6p1_00_evBoxOk 30 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_12 :
    b6p1_00_evBoxOk 30 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_13 :
    b6p1_00_evBoxOk 30 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_14 :
    b6p1_00_evBoxOk 30 ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_15 :
    b6p1_00_evBoxOk 30 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_16 :
    b6p1_00_evBoxOk 30 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_17 :
    b6p1_00_evBoxOk 30 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_18 :
    b6p1_00_evBoxOk 30 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_19 :
    b6p1_00_evBoxOk 30 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_20 :
    b6p1_00_evBoxOk 30 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_21 :
    b6p1_00_evBoxOk 30 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_00_ev30_22 :
    b6p1_00_evBoxOk 30 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6p1_00_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_m11 b6p1_00_m12 b6p1_00_m22
      b6p1_00_m11Col b6p1_00_m12Col b6p1_00_m22Col
      b6p1_00_hsI b6p1_00_hσI b6p1_00_heI
      30 48 1 31 1 b6p1_00_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_00_ev30_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
