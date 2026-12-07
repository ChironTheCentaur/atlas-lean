/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..28]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbba_ev6_0 :
    botB2bb1bbba_evBoxOk 6 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_1 :
    botB2bb1bbba_evBoxOk 6 ⟨113, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_2 :
    botB2bb1bbba_evBoxOk 6 ⟨115, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_3 :
    botB2bb1bbba_evBoxOk 6 ⟨119, 123, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_4 :
    botB2bb1bbba_evBoxOk 6 ⟨123, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_5 :
    botB2bb1bbba_evBoxOk 6 ⟨127, 131, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_6 :
    botB2bb1bbba_evBoxOk 6 ⟨131, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_7 :
    botB2bb1bbba_evBoxOk 6 ⟨135, 143, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_8 :
    botB2bb1bbba_evBoxOk 6 ⟨143, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_9 :
    botB2bb1bbba_evBoxOk 6 ⟨151, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_10 :
    botB2bb1bbba_evBoxOk 6 ⟨159, 167, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_11 :
    botB2bb1bbba_evBoxOk 6 ⟨167, 175, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_12 :
    botB2bb1bbba_evBoxOk 6 ⟨175, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_13 :
    botB2bb1bbba_evBoxOk 6 ⟨183, 191, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_14 :
    botB2bb1bbba_evBoxOk 6 ⟨191, 199, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_15 :
    botB2bb1bbba_evBoxOk 6 ⟨199, 207, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_16 :
    botB2bb1bbba_evBoxOk 6 ⟨207, 215, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_17 :
    botB2bb1bbba_evBoxOk 6 ⟨215, 223, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_18 :
    botB2bb1bbba_evBoxOk 6 ⟨223, 231, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_19 :
    botB2bb1bbba_evBoxOk 6 ⟨231, 247, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_20 :
    botB2bb1bbba_evBoxOk 6 ⟨247, 263, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_21 :
    botB2bb1bbba_evBoxOk 6 ⟨263, 279, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_22 :
    botB2bb1bbba_evBoxOk 6 ⟨279, 295, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_23 :
    botB2bb1bbba_evBoxOk 6 ⟨295, 311, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_24 :
    botB2bb1bbba_evBoxOk 6 ⟨311, 327, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_25 :
    botB2bb1bbba_evBoxOk 6 ⟨327, 343, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_26 :
    botB2bb1bbba_evBoxOk 6 ⟨343, 359, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_27 :
    botB2bb1bbba_evBoxOk 6 ⟨359, 391, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_28 :
    botB2bb1bbba_evBoxOk 6 ⟨391, 423, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_29 :
    botB2bb1bbba_evBoxOk 6 ⟨423, 455, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_30 :
    botB2bb1bbba_evBoxOk 6 ⟨455, 487, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_31 :
    botB2bb1bbba_evBoxOk 6 ⟨487, 519, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_32 :
    botB2bb1bbba_evBoxOk 6 ⟨519, 551, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_33 :
    botB2bb1bbba_evBoxOk 6 ⟨551, 583, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev6_34 :
    botB2bb1bbba_evBoxOk 6 ⟨583, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      6 40 1 7 1 botB2bb1bbba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev6_34 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev8_0 :
    botB2bb1bbba_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_1 :
    botB2bb1bbba_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_2 :
    botB2bb1bbba_evBoxOk 8 ⟨39, 41, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_3 :
    botB2bb1bbba_evBoxOk 8 ⟨41, 43, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_4 :
    botB2bb1bbba_evBoxOk 8 ⟨43, 45, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_5 :
    botB2bb1bbba_evBoxOk 8 ⟨45, 47, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_6 :
    botB2bb1bbba_evBoxOk 8 ⟨47, 49, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_7 :
    botB2bb1bbba_evBoxOk 8 ⟨49, 51, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_8 :
    botB2bb1bbba_evBoxOk 8 ⟨51, 53, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_9 :
    botB2bb1bbba_evBoxOk 8 ⟨53, 55, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_10 :
    botB2bb1bbba_evBoxOk 8 ⟨55, 59, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_11 :
    botB2bb1bbba_evBoxOk 8 ⟨59, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_12 :
    botB2bb1bbba_evBoxOk 8 ⟨63, 67, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_13 :
    botB2bb1bbba_evBoxOk 8 ⟨67, 71, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_14 :
    botB2bb1bbba_evBoxOk 8 ⟨71, 75, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_15 :
    botB2bb1bbba_evBoxOk 8 ⟨75, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_16 :
    botB2bb1bbba_evBoxOk 8 ⟨79, 83, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_17 :
    botB2bb1bbba_evBoxOk 8 ⟨83, 87, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_18 :
    botB2bb1bbba_evBoxOk 8 ⟨87, 91, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_19 :
    botB2bb1bbba_evBoxOk 8 ⟨91, 99, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_20 :
    botB2bb1bbba_evBoxOk 8 ⟨99, 107, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_21 :
    botB2bb1bbba_evBoxOk 8 ⟨107, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_22 :
    botB2bb1bbba_evBoxOk 8 ⟨115, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_23 :
    botB2bb1bbba_evBoxOk 8 ⟨123, 131, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_24 :
    botB2bb1bbba_evBoxOk 8 ⟨131, 139, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_25 :
    botB2bb1bbba_evBoxOk 8 ⟨139, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev8_26 :
    botB2bb1bbba_evBoxOk 8 ⟨147, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      8 40 1 9 1 botB2bb1bbba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev8_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev10_0 :
    botB2bb1bbba_evBoxOk 10 ⟨22, 23, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_1 :
    botB2bb1bbba_evBoxOk 10 ⟨23, 24, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_2 :
    botB2bb1bbba_evBoxOk 10 ⟨24, 25, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_3 :
    botB2bb1bbba_evBoxOk 10 ⟨25, 27, 2, 14, 6, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_4 :
    botB2bb1bbba_evBoxOk 10 ⟨27, 29, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_5 :
    botB2bb1bbba_evBoxOk 10 ⟨29, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_6 :
    botB2bb1bbba_evBoxOk 10 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_7 :
    botB2bb1bbba_evBoxOk 10 ⟨33, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_8 :
    botB2bb1bbba_evBoxOk 10 ⟨35, 37, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_9 :
    botB2bb1bbba_evBoxOk 10 ⟨37, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_10 :
    botB2bb1bbba_evBoxOk 10 ⟨39, 41, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_11 :
    botB2bb1bbba_evBoxOk 10 ⟨41, 43, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_12 :
    botB2bb1bbba_evBoxOk 10 ⟨43, 45, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_13 :
    botB2bb1bbba_evBoxOk 10 ⟨45, 47, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_14 :
    botB2bb1bbba_evBoxOk 10 ⟨47, 51, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_15 :
    botB2bb1bbba_evBoxOk 10 ⟨51, 55, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_16 :
    botB2bb1bbba_evBoxOk 10 ⟨55, 59, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_17 :
    botB2bb1bbba_evBoxOk 10 ⟨59, 63, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_18 :
    botB2bb1bbba_evBoxOk 10 ⟨63, 67, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_19 :
    botB2bb1bbba_evBoxOk 10 ⟨67, 71, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_20 :
    botB2bb1bbba_evBoxOk 10 ⟨71, 75, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev10_21 :
    botB2bb1bbba_evBoxOk 10 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      10 40 1 11 1 botB2bb1bbba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev10_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev12_0 :
    botB2bb1bbba_evBoxOk 12 ⟨26, 27, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_1 :
    botB2bb1bbba_evBoxOk 12 ⟨27, 29, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_2 :
    botB2bb1bbba_evBoxOk 12 ⟨29, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_3 :
    botB2bb1bbba_evBoxOk 12 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_4 :
    botB2bb1bbba_evBoxOk 12 ⟨33, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_5 :
    botB2bb1bbba_evBoxOk 12 ⟨35, 37, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_6 :
    botB2bb1bbba_evBoxOk 12 ⟨37, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_7 :
    botB2bb1bbba_evBoxOk 12 ⟨39, 41, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_8 :
    botB2bb1bbba_evBoxOk 12 ⟨41, 43, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_9 :
    botB2bb1bbba_evBoxOk 12 ⟨43, 45, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_10 :
    botB2bb1bbba_evBoxOk 12 ⟨45, 47, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_11 :
    botB2bb1bbba_evBoxOk 12 ⟨47, 51, 2, 9, 6, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_12 :
    botB2bb1bbba_evBoxOk 12 ⟨51, 55, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_13 :
    botB2bb1bbba_evBoxOk 12 ⟨55, 59, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_14 :
    botB2bb1bbba_evBoxOk 12 ⟨59, 63, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_15 :
    botB2bb1bbba_evBoxOk 12 ⟨63, 67, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_16 :
    botB2bb1bbba_evBoxOk 12 ⟨67, 71, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_17 :
    botB2bb1bbba_evBoxOk 12 ⟨71, 75, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev12_18 :
    botB2bb1bbba_evBoxOk 12 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      12 40 1 13 1 botB2bb1bbba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev12_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev14_0 :
    botB2bb1bbba_evBoxOk 14 ⟨15, 16, 1, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_1 :
    botB2bb1bbba_evBoxOk 14 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_2 :
    botB2bb1bbba_evBoxOk 14 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_3 :
    botB2bb1bbba_evBoxOk 14 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_4 :
    botB2bb1bbba_evBoxOk 14 ⟨19, 20, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_5 :
    botB2bb1bbba_evBoxOk 14 ⟨20, 21, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_6 :
    botB2bb1bbba_evBoxOk 14 ⟨21, 22, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_7 :
    botB2bb1bbba_evBoxOk 14 ⟨22, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_8 :
    botB2bb1bbba_evBoxOk 14 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_9 :
    botB2bb1bbba_evBoxOk 14 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_10 :
    botB2bb1bbba_evBoxOk 14 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_11 :
    botB2bb1bbba_evBoxOk 14 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_12 :
    botB2bb1bbba_evBoxOk 14 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_13 :
    botB2bb1bbba_evBoxOk 14 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_14 :
    botB2bb1bbba_evBoxOk 14 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev14_15 :
    botB2bb1bbba_evBoxOk 14 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      14 40 1 15 1 botB2bb1bbba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev14_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev16_0 :
    botB2bb1bbba_evBoxOk 16 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_1 :
    botB2bb1bbba_evBoxOk 16 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_2 :
    botB2bb1bbba_evBoxOk 16 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_3 :
    botB2bb1bbba_evBoxOk 16 ⟨20, 22, 1, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_4 :
    botB2bb1bbba_evBoxOk 16 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_5 :
    botB2bb1bbba_evBoxOk 16 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_6 :
    botB2bb1bbba_evBoxOk 16 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_7 :
    botB2bb1bbba_evBoxOk 16 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_8 :
    botB2bb1bbba_evBoxOk 16 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_9 :
    botB2bb1bbba_evBoxOk 16 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_10 :
    botB2bb1bbba_evBoxOk 16 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_11 :
    botB2bb1bbba_evBoxOk 16 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev16_12 :
    botB2bb1bbba_evBoxOk 16 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      16 40 1 17 1 botB2bb1bbba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev16_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev18_0 :
    botB2bb1bbba_evBoxOk 18 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_1 :
    botB2bb1bbba_evBoxOk 18 ⟨20, 21, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_2 :
    botB2bb1bbba_evBoxOk 18 ⟨21, 23, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_3 :
    botB2bb1bbba_evBoxOk 18 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_4 :
    botB2bb1bbba_evBoxOk 18 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_5 :
    botB2bb1bbba_evBoxOk 18 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_6 :
    botB2bb1bbba_evBoxOk 18 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_7 :
    botB2bb1bbba_evBoxOk 18 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_8 :
    botB2bb1bbba_evBoxOk 18 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_9 :
    botB2bb1bbba_evBoxOk 18 ⟨35, 37, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev18_10 :
    botB2bb1bbba_evBoxOk 18 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      18 40 1 19 1 botB2bb1bbba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev18_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev20_0 :
    botB2bb1bbba_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_1 :
    botB2bb1bbba_evBoxOk 20 ⟨22, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_2 :
    botB2bb1bbba_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_3 :
    botB2bb1bbba_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_4 :
    botB2bb1bbba_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_5 :
    botB2bb1bbba_evBoxOk 20 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_6 :
    botB2bb1bbba_evBoxOk 20 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_7 :
    botB2bb1bbba_evBoxOk 20 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_8 :
    botB2bb1bbba_evBoxOk 20 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev20_9 :
    botB2bb1bbba_evBoxOk 20 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      20 40 1 21 1 botB2bb1bbba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev20_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev22_0 :
    botB2bb1bbba_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_1 :
    botB2bb1bbba_evBoxOk 22 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_2 :
    botB2bb1bbba_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_3 :
    botB2bb1bbba_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_4 :
    botB2bb1bbba_evBoxOk 22 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_5 :
    botB2bb1bbba_evBoxOk 22 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_6 :
    botB2bb1bbba_evBoxOk 22 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_7 :
    botB2bb1bbba_evBoxOk 22 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev22_8 :
    botB2bb1bbba_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      22 40 1 23 1 botB2bb1bbba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev22_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev24_0 :
    botB2bb1bbba_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_1 :
    botB2bb1bbba_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_2 :
    botB2bb1bbba_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_3 :
    botB2bb1bbba_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_4 :
    botB2bb1bbba_evBoxOk 24 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_5 :
    botB2bb1bbba_evBoxOk 24 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_6 :
    botB2bb1bbba_evBoxOk 24 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev24_7 :
    botB2bb1bbba_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      24 40 1 25 1 botB2bb1bbba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev24_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev26_0 :
    botB2bb1bbba_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_1 :
    botB2bb1bbba_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_2 :
    botB2bb1bbba_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_3 :
    botB2bb1bbba_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_4 :
    botB2bb1bbba_evBoxOk 26 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_5 :
    botB2bb1bbba_evBoxOk 26 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev26_6 :
    botB2bb1bbba_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      26 40 1 27 1 botB2bb1bbba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev26_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev28_0 :
    botB2bb1bbba_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev28_1 :
    botB2bb1bbba_evBoxOk 28 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev28_2 :
    botB2bb1bbba_evBoxOk 28 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev28_3 :
    botB2bb1bbba_evBoxOk 28 ⟨34, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev28_4 :
    botB2bb1bbba_evBoxOk 28 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev28_5 :
    botB2bb1bbba_evBoxOk 28 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      28 40 1 29 1 botB2bb1bbba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev28_5 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
