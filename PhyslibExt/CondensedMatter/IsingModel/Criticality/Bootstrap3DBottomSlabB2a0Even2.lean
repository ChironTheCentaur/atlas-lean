/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..10]` for `botB2a0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a0_ev4_0 :
    botB2a0_evBoxOk 4 ⟨80, 81, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_1 :
    botB2a0_evBoxOk 4 ⟨81, 83, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_2 :
    botB2a0_evBoxOk 4 ⟨83, 85, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_3 :
    botB2a0_evBoxOk 4 ⟨85, 87, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_4 :
    botB2a0_evBoxOk 4 ⟨87, 89, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_5 :
    botB2a0_evBoxOk 4 ⟨89, 91, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_6 :
    botB2a0_evBoxOk 4 ⟨91, 95, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_7 :
    botB2a0_evBoxOk 4 ⟨95, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_8 :
    botB2a0_evBoxOk 4 ⟨99, 103, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_9 :
    botB2a0_evBoxOk 4 ⟨103, 107, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_10 :
    botB2a0_evBoxOk 4 ⟨107, 111, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_11 :
    botB2a0_evBoxOk 4 ⟨111, 115, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_12 :
    botB2a0_evBoxOk 4 ⟨115, 119, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_13 :
    botB2a0_evBoxOk 4 ⟨119, 123, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_14 :
    botB2a0_evBoxOk 4 ⟨123, 127, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_15 :
    botB2a0_evBoxOk 4 ⟨127, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_16 :
    botB2a0_evBoxOk 4 ⟨135, 143, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_17 :
    botB2a0_evBoxOk 4 ⟨143, 151, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_18 :
    botB2a0_evBoxOk 4 ⟨151, 159, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_19 :
    botB2a0_evBoxOk 4 ⟨159, 167, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_20 :
    botB2a0_evBoxOk 4 ⟨167, 175, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_21 :
    botB2a0_evBoxOk 4 ⟨175, 191, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_22 :
    botB2a0_evBoxOk 4 ⟨191, 207, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_23 :
    botB2a0_evBoxOk 4 ⟨207, 223, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_24 :
    botB2a0_evBoxOk 4 ⟨223, 239, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_25 :
    botB2a0_evBoxOk 4 ⟨239, 255, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_26 :
    botB2a0_evBoxOk 4 ⟨255, 271, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_27 :
    botB2a0_evBoxOk 4 ⟨271, 303, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_28 :
    botB2a0_evBoxOk 4 ⟨303, 335, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_29 :
    botB2a0_evBoxOk 4 ⟨335, 367, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_30 :
    botB2a0_evBoxOk 4 ⟨367, 399, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_31 :
    botB2a0_evBoxOk 4 ⟨399, 431, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_32 :
    botB2a0_evBoxOk 4 ⟨431, 463, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_33 :
    botB2a0_evBoxOk 4 ⟨463, 527, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_34 :
    botB2a0_evBoxOk 4 ⟨1054, 1135, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev4_35 :
    botB2a0_evBoxOk 4 ⟨1135, 1216, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a0_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      botB2a0_m11Col botB2a0_m12Col botB2a0_m22Col
      botB2a0_hsI botB2a0_hσI botB2a0_heI
      4 38 1 5 1 botB2a0_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev4_35 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2a0_ev6_0 :
    botB2a0_evBoxOk 6 ⟨28, 29, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_1 :
    botB2a0_evBoxOk 6 ⟨29, 30, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_2 :
    botB2a0_evBoxOk 6 ⟨30, 31, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_3 :
    botB2a0_evBoxOk 6 ⟨31, 33, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_4 :
    botB2a0_evBoxOk 6 ⟨33, 35, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_5 :
    botB2a0_evBoxOk 6 ⟨35, 37, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_6 :
    botB2a0_evBoxOk 6 ⟨37, 39, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_7 :
    botB2a0_evBoxOk 6 ⟨39, 41, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_8 :
    botB2a0_evBoxOk 6 ⟨41, 43, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_9 :
    botB2a0_evBoxOk 6 ⟨43, 47, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_10 :
    botB2a0_evBoxOk 6 ⟨47, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_11 :
    botB2a0_evBoxOk 6 ⟨51, 55, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_12 :
    botB2a0_evBoxOk 6 ⟨55, 59, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_13 :
    botB2a0_evBoxOk 6 ⟨59, 63, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_14 :
    botB2a0_evBoxOk 6 ⟨63, 67, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_15 :
    botB2a0_evBoxOk 6 ⟨67, 75, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_16 :
    botB2a0_evBoxOk 6 ⟨75, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_17 :
    botB2a0_evBoxOk 6 ⟨83, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_18 :
    botB2a0_evBoxOk 6 ⟨91, 99, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_19 :
    botB2a0_evBoxOk 6 ⟨99, 107, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_20 :
    botB2a0_evBoxOk 6 ⟨107, 115, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_21 :
    botB2a0_evBoxOk 6 ⟨115, 123, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_22 :
    botB2a0_evBoxOk 6 ⟨123, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev6_23 :
    botB2a0_evBoxOk 6 ⟨139, 152, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a0_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      botB2a0_m11Col botB2a0_m12Col botB2a0_m22Col
      botB2a0_hsI botB2a0_hσI botB2a0_heI
      6 38 1 7 1 botB2a0_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev6_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2a0_ev8_0 :
    botB2a0_evBoxOk 8 ⟨18, 19, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_1 :
    botB2a0_evBoxOk 8 ⟨19, 20, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_2 :
    botB2a0_evBoxOk 8 ⟨20, 21, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_3 :
    botB2a0_evBoxOk 8 ⟨21, 22, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_4 :
    botB2a0_evBoxOk 8 ⟨11, 12, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_5 :
    botB2a0_evBoxOk 8 ⟨12, 13, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_6 :
    botB2a0_evBoxOk 8 ⟨13, 14, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_7 :
    botB2a0_evBoxOk 8 ⟨14, 15, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_8 :
    botB2a0_evBoxOk 8 ⟨15, 16, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_9 :
    botB2a0_evBoxOk 8 ⟨16, 17, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_10 :
    botB2a0_evBoxOk 8 ⟨17, 19, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_11 :
    botB2a0_evBoxOk 8 ⟨19, 21, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_12 :
    botB2a0_evBoxOk 8 ⟨21, 23, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_13 :
    botB2a0_evBoxOk 8 ⟨23, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_14 :
    botB2a0_evBoxOk 8 ⟨25, 27, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_15 :
    botB2a0_evBoxOk 8 ⟨27, 29, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_16 :
    botB2a0_evBoxOk 8 ⟨29, 31, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_17 :
    botB2a0_evBoxOk 8 ⟨31, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev8_18 :
    botB2a0_evBoxOk 8 ⟨35, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a0_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      botB2a0_m11Col botB2a0_m12Col botB2a0_m22Col
      botB2a0_hsI botB2a0_hσI botB2a0_heI
      8 38 1 9 1 botB2a0_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev8_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2a0_ev10_0 :
    botB2a0_evBoxOk 10 ⟨22, 23, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_1 :
    botB2a0_evBoxOk 10 ⟨23, 25, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_2 :
    botB2a0_evBoxOk 10 ⟨25, 27, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_3 :
    botB2a0_evBoxOk 10 ⟨27, 29, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_4 :
    botB2a0_evBoxOk 10 ⟨29, 31, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_5 :
    botB2a0_evBoxOk 10 ⟨31, 33, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_6 :
    botB2a0_evBoxOk 10 ⟨33, 35, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_7 :
    botB2a0_evBoxOk 10 ⟨35, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_8 :
    botB2a0_evBoxOk 10 ⟨39, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_9 :
    botB2a0_evBoxOk 10 ⟨43, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_10 :
    botB2a0_evBoxOk 10 ⟨47, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_11 :
    botB2a0_evBoxOk 10 ⟨51, 55, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_12 :
    botB2a0_evBoxOk 10 ⟨55, 59, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_13 :
    botB2a0_evBoxOk 10 ⟨59, 67, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev10_14 :
    botB2a0_evBoxOk 10 ⟨67, 76, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem botB2a0_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      botB2a0_m11Col botB2a0_m12Col botB2a0_m22Col
      botB2a0_hsI botB2a0_hσI botB2a0_heI
      10 38 1 11 1 botB2a0_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev10_14 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
