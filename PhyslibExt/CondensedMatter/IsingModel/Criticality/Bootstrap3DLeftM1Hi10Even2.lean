/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5060] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm1Hi10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi10_ev4_0 :
    lm1Hi10_evBoxOk 4 ⟨160, 161, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_1 :
    lm1Hi10_evBoxOk 4 ⟨161, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_2 :
    lm1Hi10_evBoxOk 4 ⟨163, 165, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_3 :
    lm1Hi10_evBoxOk 4 ⟨165, 169, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_4 :
    lm1Hi10_evBoxOk 4 ⟨169, 173, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_5 :
    lm1Hi10_evBoxOk 4 ⟨173, 177, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_6 :
    lm1Hi10_evBoxOk 4 ⟨177, 181, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_7 :
    lm1Hi10_evBoxOk 4 ⟨181, 185, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_8 :
    lm1Hi10_evBoxOk 4 ⟨185, 189, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_9 :
    lm1Hi10_evBoxOk 4 ⟨189, 193, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_10 :
    lm1Hi10_evBoxOk 4 ⟨193, 201, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_11 :
    lm1Hi10_evBoxOk 4 ⟨201, 209, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_12 :
    lm1Hi10_evBoxOk 4 ⟨209, 217, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_13 :
    lm1Hi10_evBoxOk 4 ⟨217, 225, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_14 :
    lm1Hi10_evBoxOk 4 ⟨225, 233, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_15 :
    lm1Hi10_evBoxOk 4 ⟨233, 241, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_16 :
    lm1Hi10_evBoxOk 4 ⟨241, 249, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_17 :
    lm1Hi10_evBoxOk 4 ⟨249, 257, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_18 :
    lm1Hi10_evBoxOk 4 ⟨257, 265, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_19 :
    lm1Hi10_evBoxOk 4 ⟨265, 273, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_20 :
    lm1Hi10_evBoxOk 4 ⟨273, 281, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_21 :
    lm1Hi10_evBoxOk 4 ⟨281, 289, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_22 :
    lm1Hi10_evBoxOk 4 ⟨289, 297, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_23 :
    lm1Hi10_evBoxOk 4 ⟨297, 305, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_24 :
    lm1Hi10_evBoxOk 4 ⟨305, 321, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_25 :
    lm1Hi10_evBoxOk 4 ⟨321, 337, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_26 :
    lm1Hi10_evBoxOk 4 ⟨337, 353, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_27 :
    lm1Hi10_evBoxOk 4 ⟨353, 369, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_28 :
    lm1Hi10_evBoxOk 4 ⟨369, 385, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_29 :
    lm1Hi10_evBoxOk 4 ⟨385, 401, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_30 :
    lm1Hi10_evBoxOk 4 ⟨401, 417, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_31 :
    lm1Hi10_evBoxOk 4 ⟨417, 433, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_32 :
    lm1Hi10_evBoxOk 4 ⟨433, 449, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_33 :
    lm1Hi10_evBoxOk 4 ⟨449, 481, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_34 :
    lm1Hi10_evBoxOk 4 ⟨481, 513, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_35 :
    lm1Hi10_evBoxOk 4 ⟨513, 545, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_36 :
    lm1Hi10_evBoxOk 4 ⟨545, 577, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_37 :
    lm1Hi10_evBoxOk 4 ⟨577, 609, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_38 :
    lm1Hi10_evBoxOk 4 ⟨609, 641, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_39 :
    lm1Hi10_evBoxOk 4 ⟨641, 673, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_40 :
    lm1Hi10_evBoxOk 4 ⟨673, 705, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_41 :
    lm1Hi10_evBoxOk 4 ⟨705, 737, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_42 :
    lm1Hi10_evBoxOk 4 ⟨737, 801, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_43 :
    lm1Hi10_evBoxOk 4 ⟨801, 865, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_44 :
    lm1Hi10_evBoxOk 4 ⟨865, 929, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_45 :
    lm1Hi10_evBoxOk 4 ⟨929, 993, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_46 :
    lm1Hi10_evBoxOk 4 ⟨993, 1057, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev4_47 :
    lm1Hi10_evBoxOk 4 ⟨1057, 1152, 32, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi10_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi10_m11 lm1Hi10_m12 lm1Hi10_m22
      lm1Hi10_m11Col lm1Hi10_m12Col lm1Hi10_m22Col
      lm1Hi10_hsI lm1Hi10_hσI lm1Hi10_heI
      4 36 1 5 1 lm1Hi10_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev4_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi10_ev6_0 :
    lm1Hi10_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_1 :
    lm1Hi10_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_2 :
    lm1Hi10_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_3 :
    lm1Hi10_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_4 :
    lm1Hi10_evBoxOk 6 ⟨63, 67, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_5 :
    lm1Hi10_evBoxOk 6 ⟨67, 71, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_6 :
    lm1Hi10_evBoxOk 6 ⟨71, 75, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_7 :
    lm1Hi10_evBoxOk 6 ⟨75, 79, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_8 :
    lm1Hi10_evBoxOk 6 ⟨79, 83, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_9 :
    lm1Hi10_evBoxOk 6 ⟨83, 87, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_10 :
    lm1Hi10_evBoxOk 6 ⟨87, 91, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_11 :
    lm1Hi10_evBoxOk 6 ⟨91, 95, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_12 :
    lm1Hi10_evBoxOk 6 ⟨95, 99, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_13 :
    lm1Hi10_evBoxOk 6 ⟨99, 103, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_14 :
    lm1Hi10_evBoxOk 6 ⟨103, 107, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_15 :
    lm1Hi10_evBoxOk 6 ⟨107, 115, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_16 :
    lm1Hi10_evBoxOk 6 ⟨115, 123, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_17 :
    lm1Hi10_evBoxOk 6 ⟨123, 131, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_18 :
    lm1Hi10_evBoxOk 6 ⟨131, 139, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_19 :
    lm1Hi10_evBoxOk 6 ⟨139, 147, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_20 :
    lm1Hi10_evBoxOk 6 ⟨147, 155, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_21 :
    lm1Hi10_evBoxOk 6 ⟨155, 163, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_22 :
    lm1Hi10_evBoxOk 6 ⟨163, 171, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_23 :
    lm1Hi10_evBoxOk 6 ⟨171, 179, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_24 :
    lm1Hi10_evBoxOk 6 ⟨179, 187, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_25 :
    lm1Hi10_evBoxOk 6 ⟨187, 203, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_26 :
    lm1Hi10_evBoxOk 6 ⟨203, 219, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_27 :
    lm1Hi10_evBoxOk 6 ⟨219, 235, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_28 :
    lm1Hi10_evBoxOk 6 ⟨235, 251, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_29 :
    lm1Hi10_evBoxOk 6 ⟨251, 267, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi10_ev6_30 :
    lm1Hi10_evBoxOk 6 ⟨267, 288, 8, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi10_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi10_m11 lm1Hi10_m12 lm1Hi10_m22
      lm1Hi10_m11Col lm1Hi10_m12Col lm1Hi10_m22Col
      lm1Hi10_hsI lm1Hi10_hσI lm1Hi10_heI
      6 36 1 7 1 lm1Hi10_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi10_ev6_30 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
