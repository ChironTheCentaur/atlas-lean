/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5000, 0.5030] x [0.9500, 0.9750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm1Hi01a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01a_ev4_0 :
    lm1Hi01a_evBoxOk 4 ⟨80, 81, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_1 :
    lm1Hi01a_evBoxOk 4 ⟨81, 82, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_2 :
    lm1Hi01a_evBoxOk 4 ⟨82, 83, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_3 :
    lm1Hi01a_evBoxOk 4 ⟨83, 85, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_4 :
    lm1Hi01a_evBoxOk 4 ⟨85, 87, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_5 :
    lm1Hi01a_evBoxOk 4 ⟨87, 89, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_6 :
    lm1Hi01a_evBoxOk 4 ⟨89, 91, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_7 :
    lm1Hi01a_evBoxOk 4 ⟨91, 93, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_8 :
    lm1Hi01a_evBoxOk 4 ⟨93, 95, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_9 :
    lm1Hi01a_evBoxOk 4 ⟨95, 97, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_10 :
    lm1Hi01a_evBoxOk 4 ⟨97, 99, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_11 :
    lm1Hi01a_evBoxOk 4 ⟨99, 103, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_12 :
    lm1Hi01a_evBoxOk 4 ⟨103, 107, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_13 :
    lm1Hi01a_evBoxOk 4 ⟨107, 111, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_14 :
    lm1Hi01a_evBoxOk 4 ⟨111, 115, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_15 :
    lm1Hi01a_evBoxOk 4 ⟨115, 119, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_16 :
    lm1Hi01a_evBoxOk 4 ⟨119, 123, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_17 :
    lm1Hi01a_evBoxOk 4 ⟨123, 127, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_18 :
    lm1Hi01a_evBoxOk 4 ⟨127, 131, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_19 :
    lm1Hi01a_evBoxOk 4 ⟨131, 135, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_20 :
    lm1Hi01a_evBoxOk 4 ⟨135, 139, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_21 :
    lm1Hi01a_evBoxOk 4 ⟨139, 143, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_22 :
    lm1Hi01a_evBoxOk 4 ⟨143, 147, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_23 :
    lm1Hi01a_evBoxOk 4 ⟨147, 151, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_24 :
    lm1Hi01a_evBoxOk 4 ⟨151, 159, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_25 :
    lm1Hi01a_evBoxOk 4 ⟨159, 167, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_26 :
    lm1Hi01a_evBoxOk 4 ⟨167, 175, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_27 :
    lm1Hi01a_evBoxOk 4 ⟨175, 183, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_28 :
    lm1Hi01a_evBoxOk 4 ⟨183, 191, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_29 :
    lm1Hi01a_evBoxOk 4 ⟨191, 199, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_30 :
    lm1Hi01a_evBoxOk 4 ⟨199, 207, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_31 :
    lm1Hi01a_evBoxOk 4 ⟨207, 215, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_32 :
    lm1Hi01a_evBoxOk 4 ⟨215, 223, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_33 :
    lm1Hi01a_evBoxOk 4 ⟨223, 239, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_34 :
    lm1Hi01a_evBoxOk 4 ⟨239, 255, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_35 :
    lm1Hi01a_evBoxOk 4 ⟨255, 271, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_36 :
    lm1Hi01a_evBoxOk 4 ⟨271, 287, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_37 :
    lm1Hi01a_evBoxOk 4 ⟨287, 303, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_38 :
    lm1Hi01a_evBoxOk 4 ⟨303, 319, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_39 :
    lm1Hi01a_evBoxOk 4 ⟨319, 335, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_40 :
    lm1Hi01a_evBoxOk 4 ⟨335, 351, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_41 :
    lm1Hi01a_evBoxOk 4 ⟨351, 367, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_42 :
    lm1Hi01a_evBoxOk 4 ⟨367, 399, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_43 :
    lm1Hi01a_evBoxOk 4 ⟨399, 431, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_44 :
    lm1Hi01a_evBoxOk 4 ⟨431, 463, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_45 :
    lm1Hi01a_evBoxOk 4 ⟨463, 495, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_46 :
    lm1Hi01a_evBoxOk 4 ⟨495, 527, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev4_47 :
    lm1Hi01a_evBoxOk 4 ⟨527, 576, 16, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi01a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01a_m11 lm1Hi01a_m12 lm1Hi01a_m22
      lm1Hi01a_m11Col lm1Hi01a_m12Col lm1Hi01a_m22Col
      lm1Hi01a_hsI lm1Hi01a_hσI lm1Hi01a_heI
      4 36 1 5 1 lm1Hi01a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev4_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01a_ev6_0 :
    lm1Hi01a_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_1 :
    lm1Hi01a_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_2 :
    lm1Hi01a_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_3 :
    lm1Hi01a_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_4 :
    lm1Hi01a_evBoxOk 6 ⟨63, 67, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_5 :
    lm1Hi01a_evBoxOk 6 ⟨67, 71, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_6 :
    lm1Hi01a_evBoxOk 6 ⟨71, 75, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_7 :
    lm1Hi01a_evBoxOk 6 ⟨75, 79, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_8 :
    lm1Hi01a_evBoxOk 6 ⟨79, 83, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_9 :
    lm1Hi01a_evBoxOk 6 ⟨83, 87, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_10 :
    lm1Hi01a_evBoxOk 6 ⟨87, 91, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_11 :
    lm1Hi01a_evBoxOk 6 ⟨91, 95, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_12 :
    lm1Hi01a_evBoxOk 6 ⟨95, 99, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_13 :
    lm1Hi01a_evBoxOk 6 ⟨99, 103, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_14 :
    lm1Hi01a_evBoxOk 6 ⟨103, 107, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_15 :
    lm1Hi01a_evBoxOk 6 ⟨107, 111, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_16 :
    lm1Hi01a_evBoxOk 6 ⟨111, 119, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_17 :
    lm1Hi01a_evBoxOk 6 ⟨119, 127, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_18 :
    lm1Hi01a_evBoxOk 6 ⟨127, 135, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_19 :
    lm1Hi01a_evBoxOk 6 ⟨135, 143, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_20 :
    lm1Hi01a_evBoxOk 6 ⟨143, 151, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_21 :
    lm1Hi01a_evBoxOk 6 ⟨151, 159, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_22 :
    lm1Hi01a_evBoxOk 6 ⟨159, 167, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_23 :
    lm1Hi01a_evBoxOk 6 ⟨167, 175, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_24 :
    lm1Hi01a_evBoxOk 6 ⟨175, 183, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_25 :
    lm1Hi01a_evBoxOk 6 ⟨183, 191, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_26 :
    lm1Hi01a_evBoxOk 6 ⟨191, 207, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_27 :
    lm1Hi01a_evBoxOk 6 ⟨207, 223, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_28 :
    lm1Hi01a_evBoxOk 6 ⟨223, 239, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_29 :
    lm1Hi01a_evBoxOk 6 ⟨239, 255, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_30 :
    lm1Hi01a_evBoxOk 6 ⟨255, 271, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01a_ev6_31 :
    lm1Hi01a_evBoxOk 6 ⟨271, 288, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi01a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01a_m11 lm1Hi01a_m12 lm1Hi01a_m22
      lm1Hi01a_m11Col lm1Hi01a_m12Col lm1Hi01a_m22Col
      lm1Hi01a_hsI lm1Hi01a_hσI lm1Hi01a_heI
      6 36 1 7 1 lm1Hi01a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01a_ev6_31 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
