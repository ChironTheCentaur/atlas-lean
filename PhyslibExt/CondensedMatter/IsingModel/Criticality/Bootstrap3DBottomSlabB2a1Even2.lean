/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [0.9500, 1.0000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `botB2a1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a1_ev4_0 :
    botB2a1_evBoxOk 4 ⟨80, 81, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_1 :
    botB2a1_evBoxOk 4 ⟨81, 83, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_2 :
    botB2a1_evBoxOk 4 ⟨83, 85, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_3 :
    botB2a1_evBoxOk 4 ⟨85, 87, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_4 :
    botB2a1_evBoxOk 4 ⟨87, 89, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_5 :
    botB2a1_evBoxOk 4 ⟨89, 91, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_6 :
    botB2a1_evBoxOk 4 ⟨91, 93, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_7 :
    botB2a1_evBoxOk 4 ⟨93, 95, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_8 :
    botB2a1_evBoxOk 4 ⟨95, 97, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_9 :
    botB2a1_evBoxOk 4 ⟨97, 99, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_10 :
    botB2a1_evBoxOk 4 ⟨99, 101, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_11 :
    botB2a1_evBoxOk 4 ⟨101, 103, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_12 :
    botB2a1_evBoxOk 4 ⟨103, 105, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_13 :
    botB2a1_evBoxOk 4 ⟨105, 109, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_14 :
    botB2a1_evBoxOk 4 ⟨109, 113, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_15 :
    botB2a1_evBoxOk 4 ⟨113, 117, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_16 :
    botB2a1_evBoxOk 4 ⟨117, 121, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_17 :
    botB2a1_evBoxOk 4 ⟨121, 125, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_18 :
    botB2a1_evBoxOk 4 ⟨125, 129, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_19 :
    botB2a1_evBoxOk 4 ⟨129, 137, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_20 :
    botB2a1_evBoxOk 4 ⟨137, 145, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_21 :
    botB2a1_evBoxOk 4 ⟨145, 153, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_22 :
    botB2a1_evBoxOk 4 ⟨153, 161, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_23 :
    botB2a1_evBoxOk 4 ⟨161, 169, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_24 :
    botB2a1_evBoxOk 4 ⟨169, 177, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_25 :
    botB2a1_evBoxOk 4 ⟨177, 193, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_26 :
    botB2a1_evBoxOk 4 ⟨193, 209, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_27 :
    botB2a1_evBoxOk 4 ⟨209, 225, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_28 :
    botB2a1_evBoxOk 4 ⟨225, 241, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_29 :
    botB2a1_evBoxOk 4 ⟨241, 257, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_30 :
    botB2a1_evBoxOk 4 ⟨257, 273, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_31 :
    botB2a1_evBoxOk 4 ⟨273, 305, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_32 :
    botB2a1_evBoxOk 4 ⟨305, 337, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_33 :
    botB2a1_evBoxOk 4 ⟨337, 369, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_34 :
    botB2a1_evBoxOk 4 ⟨369, 401, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_35 :
    botB2a1_evBoxOk 4 ⟨401, 433, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_36 :
    botB2a1_evBoxOk 4 ⟨433, 465, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_37 :
    botB2a1_evBoxOk 4 ⟨465, 529, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_38 :
    botB2a1_evBoxOk 4 ⟨1058, 1137, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev4_39 :
    botB2a1_evBoxOk 4 ⟨1137, 1216, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a1_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_m11 botB2a1_m12 botB2a1_m22
      botB2a1_m11Col botB2a1_m12Col botB2a1_m22Col
      botB2a1_hsI botB2a1_hσI botB2a1_heI
      4 38 1 5 1 botB2a1_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev4_39 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2a1_ev6_0 :
    botB2a1_evBoxOk 6 ⟨28, 29, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_1 :
    botB2a1_evBoxOk 6 ⟨29, 30, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_2 :
    botB2a1_evBoxOk 6 ⟨30, 31, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_3 :
    botB2a1_evBoxOk 6 ⟨31, 33, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_4 :
    botB2a1_evBoxOk 6 ⟨33, 35, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_5 :
    botB2a1_evBoxOk 6 ⟨35, 37, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_6 :
    botB2a1_evBoxOk 6 ⟨37, 39, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_7 :
    botB2a1_evBoxOk 6 ⟨39, 41, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_8 :
    botB2a1_evBoxOk 6 ⟨41, 43, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_9 :
    botB2a1_evBoxOk 6 ⟨43, 45, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_10 :
    botB2a1_evBoxOk 6 ⟨45, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_11 :
    botB2a1_evBoxOk 6 ⟨49, 53, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_12 :
    botB2a1_evBoxOk 6 ⟨53, 57, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_13 :
    botB2a1_evBoxOk 6 ⟨57, 61, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_14 :
    botB2a1_evBoxOk 6 ⟨61, 65, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_15 :
    botB2a1_evBoxOk 6 ⟨65, 69, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_16 :
    botB2a1_evBoxOk 6 ⟨69, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_17 :
    botB2a1_evBoxOk 6 ⟨77, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_18 :
    botB2a1_evBoxOk 6 ⟨85, 93, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_19 :
    botB2a1_evBoxOk 6 ⟨93, 101, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_20 :
    botB2a1_evBoxOk 6 ⟨101, 109, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_21 :
    botB2a1_evBoxOk 6 ⟨109, 117, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_22 :
    botB2a1_evBoxOk 6 ⟨117, 133, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_23 :
    botB2a1_evBoxOk 6 ⟨266, 285, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev6_24 :
    botB2a1_evBoxOk 6 ⟨285, 304, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a1_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_m11 botB2a1_m12 botB2a1_m22
      botB2a1_m11Col botB2a1_m12Col botB2a1_m22Col
      botB2a1_hsI botB2a1_hσI botB2a1_heI
      6 38 1 7 1 botB2a1_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev6_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2a1_ev8_0 :
    botB2a1_evBoxOk 8 ⟨18, 19, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_1 :
    botB2a1_evBoxOk 8 ⟨19, 20, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_2 :
    botB2a1_evBoxOk 8 ⟨20, 21, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_3 :
    botB2a1_evBoxOk 8 ⟨21, 22, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_4 :
    botB2a1_evBoxOk 8 ⟨11, 12, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_5 :
    botB2a1_evBoxOk 8 ⟨12, 13, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_6 :
    botB2a1_evBoxOk 8 ⟨13, 14, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_7 :
    botB2a1_evBoxOk 8 ⟨14, 15, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_8 :
    botB2a1_evBoxOk 8 ⟨15, 16, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_9 :
    botB2a1_evBoxOk 8 ⟨16, 17, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_10 :
    botB2a1_evBoxOk 8 ⟨17, 18, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_11 :
    botB2a1_evBoxOk 8 ⟨18, 20, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_12 :
    botB2a1_evBoxOk 8 ⟨20, 22, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_13 :
    botB2a1_evBoxOk 8 ⟨22, 24, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_14 :
    botB2a1_evBoxOk 8 ⟨24, 26, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_15 :
    botB2a1_evBoxOk 8 ⟨26, 28, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_16 :
    botB2a1_evBoxOk 8 ⟨28, 30, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_17 :
    botB2a1_evBoxOk 8 ⟨30, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a1_ev8_18 :
    botB2a1_evBoxOk 8 ⟨34, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a1_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_m11 botB2a1_m12 botB2a1_m22
      botB2a1_m11Col botB2a1_m12Col botB2a1_m22Col
      botB2a1_hsI botB2a1_hσI botB2a1_heI
      8 38 1 9 1 botB2a1_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a1_ev8_18 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
