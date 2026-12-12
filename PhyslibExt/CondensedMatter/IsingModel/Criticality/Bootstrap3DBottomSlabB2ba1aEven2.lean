/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [1.0875, 1.1062]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `botB2ba1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1a_ev4_0 :
    botB2ba1a_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_1 :
    botB2ba1a_evBoxOk 4 ⟨81, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_2 :
    botB2ba1a_evBoxOk 4 ⟨83, 85, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_3 :
    botB2ba1a_evBoxOk 4 ⟨85, 87, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_4 :
    botB2ba1a_evBoxOk 4 ⟨87, 89, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_5 :
    botB2ba1a_evBoxOk 4 ⟨89, 91, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_6 :
    botB2ba1a_evBoxOk 4 ⟨91, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_7 :
    botB2ba1a_evBoxOk 4 ⟨93, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_8 :
    botB2ba1a_evBoxOk 4 ⟨95, 97, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_9 :
    botB2ba1a_evBoxOk 4 ⟨97, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_10 :
    botB2ba1a_evBoxOk 4 ⟨99, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_11 :
    botB2ba1a_evBoxOk 4 ⟨101, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_12 :
    botB2ba1a_evBoxOk 4 ⟨103, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_13 :
    botB2ba1a_evBoxOk 4 ⟨105, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_14 :
    botB2ba1a_evBoxOk 4 ⟨107, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_15 :
    botB2ba1a_evBoxOk 4 ⟨109, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_16 :
    botB2ba1a_evBoxOk 4 ⟨111, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_17 :
    botB2ba1a_evBoxOk 4 ⟨113, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_18 :
    botB2ba1a_evBoxOk 4 ⟨115, 117, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_19 :
    botB2ba1a_evBoxOk 4 ⟨117, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_20 :
    botB2ba1a_evBoxOk 4 ⟨119, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_21 :
    botB2ba1a_evBoxOk 4 ⟨123, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_22 :
    botB2ba1a_evBoxOk 4 ⟨127, 131, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_23 :
    botB2ba1a_evBoxOk 4 ⟨131, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_24 :
    botB2ba1a_evBoxOk 4 ⟨135, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_25 :
    botB2ba1a_evBoxOk 4 ⟨139, 143, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_26 :
    botB2ba1a_evBoxOk 4 ⟨143, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_27 :
    botB2ba1a_evBoxOk 4 ⟨151, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_28 :
    botB2ba1a_evBoxOk 4 ⟨159, 167, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_29 :
    botB2ba1a_evBoxOk 4 ⟨167, 175, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_30 :
    botB2ba1a_evBoxOk 4 ⟨175, 183, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_31 :
    botB2ba1a_evBoxOk 4 ⟨183, 191, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_32 :
    botB2ba1a_evBoxOk 4 ⟨191, 207, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_33 :
    botB2ba1a_evBoxOk 4 ⟨207, 223, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_34 :
    botB2ba1a_evBoxOk 4 ⟨223, 239, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_35 :
    botB2ba1a_evBoxOk 4 ⟨239, 255, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_36 :
    botB2ba1a_evBoxOk 4 ⟨255, 271, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_37 :
    botB2ba1a_evBoxOk 4 ⟨271, 287, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_38 :
    botB2ba1a_evBoxOk 4 ⟨287, 303, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_39 :
    botB2ba1a_evBoxOk 4 ⟨303, 335, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_40 :
    botB2ba1a_evBoxOk 4 ⟨335, 367, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_41 :
    botB2ba1a_evBoxOk 4 ⟨367, 399, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_42 :
    botB2ba1a_evBoxOk 4 ⟨399, 431, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_43 :
    botB2ba1a_evBoxOk 4 ⟨431, 463, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_44 :
    botB2ba1a_evBoxOk 4 ⟨463, 495, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_45 :
    botB2ba1a_evBoxOk 4 ⟨495, 527, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_46 :
    botB2ba1a_evBoxOk 4 ⟨527, 591, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev4_47 :
    botB2ba1a_evBoxOk 4 ⟨591, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba1a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_m11 botB2ba1a_m12 botB2ba1a_m22
      botB2ba1a_m11Col botB2ba1a_m12Col botB2ba1a_m22Col
      botB2ba1a_hsI botB2ba1a_hσI botB2ba1a_heI
      4 40 1 5 1 botB2ba1a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev4_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_ev6_0 :
    botB2ba1a_evBoxOk 6 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_1 :
    botB2ba1a_evBoxOk 6 ⟨57, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_2 :
    botB2ba1a_evBoxOk 6 ⟨59, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_3 :
    botB2ba1a_evBoxOk 6 ⟨61, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_4 :
    botB2ba1a_evBoxOk 6 ⟨63, 65, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_5 :
    botB2ba1a_evBoxOk 6 ⟨65, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_6 :
    botB2ba1a_evBoxOk 6 ⟨69, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_7 :
    botB2ba1a_evBoxOk 6 ⟨73, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_8 :
    botB2ba1a_evBoxOk 6 ⟨77, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_9 :
    botB2ba1a_evBoxOk 6 ⟨81, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_10 :
    botB2ba1a_evBoxOk 6 ⟨85, 89, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_11 :
    botB2ba1a_evBoxOk 6 ⟨89, 93, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_12 :
    botB2ba1a_evBoxOk 6 ⟨93, 97, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_13 :
    botB2ba1a_evBoxOk 6 ⟨97, 105, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_14 :
    botB2ba1a_evBoxOk 6 ⟨105, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_15 :
    botB2ba1a_evBoxOk 6 ⟨113, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_16 :
    botB2ba1a_evBoxOk 6 ⟨121, 129, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_17 :
    botB2ba1a_evBoxOk 6 ⟨129, 137, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_18 :
    botB2ba1a_evBoxOk 6 ⟨137, 145, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_19 :
    botB2ba1a_evBoxOk 6 ⟨145, 153, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_20 :
    botB2ba1a_evBoxOk 6 ⟨153, 169, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_21 :
    botB2ba1a_evBoxOk 6 ⟨169, 185, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_22 :
    botB2ba1a_evBoxOk 6 ⟨185, 201, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_23 :
    botB2ba1a_evBoxOk 6 ⟨201, 217, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_24 :
    botB2ba1a_evBoxOk 6 ⟨217, 233, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_25 :
    botB2ba1a_evBoxOk 6 ⟨233, 249, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_26 :
    botB2ba1a_evBoxOk 6 ⟨249, 265, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_27 :
    botB2ba1a_evBoxOk 6 ⟨265, 297, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1a_ev6_28 :
    botB2ba1a_evBoxOk 6 ⟨297, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba1a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_m11 botB2ba1a_m12 botB2ba1a_m22
      botB2ba1a_m11Col botB2ba1a_m12Col botB2ba1a_m22Col
      botB2ba1a_hsI botB2ba1a_hσI botB2ba1a_heI
      6 40 1 7 1 botB2ba1a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_ev6_28 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
