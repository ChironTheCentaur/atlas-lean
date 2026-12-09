/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..8]` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_ev4_0 :
    botB2ba1bba_evBoxOk 4 ⟨80, 81, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_1 :
    botB2ba1bba_evBoxOk 4 ⟨81, 83, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_2 :
    botB2ba1bba_evBoxOk 4 ⟨83, 85, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_3 :
    botB2ba1bba_evBoxOk 4 ⟨85, 87, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_4 :
    botB2ba1bba_evBoxOk 4 ⟨87, 89, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_5 :
    botB2ba1bba_evBoxOk 4 ⟨89, 91, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_6 :
    botB2ba1bba_evBoxOk 4 ⟨91, 93, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_7 :
    botB2ba1bba_evBoxOk 4 ⟨93, 95, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_8 :
    botB2ba1bba_evBoxOk 4 ⟨95, 97, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_9 :
    botB2ba1bba_evBoxOk 4 ⟨97, 99, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_10 :
    botB2ba1bba_evBoxOk 4 ⟨99, 101, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_11 :
    botB2ba1bba_evBoxOk 4 ⟨101, 103, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_12 :
    botB2ba1bba_evBoxOk 4 ⟨103, 105, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_13 :
    botB2ba1bba_evBoxOk 4 ⟨105, 107, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_14 :
    botB2ba1bba_evBoxOk 4 ⟨107, 109, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_15 :
    botB2ba1bba_evBoxOk 4 ⟨109, 111, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_16 :
    botB2ba1bba_evBoxOk 4 ⟨111, 113, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_17 :
    botB2ba1bba_evBoxOk 4 ⟨113, 115, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_18 :
    botB2ba1bba_evBoxOk 4 ⟨115, 117, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_19 :
    botB2ba1bba_evBoxOk 4 ⟨117, 119, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_20 :
    botB2ba1bba_evBoxOk 4 ⟨119, 121, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_21 :
    botB2ba1bba_evBoxOk 4 ⟨121, 125, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_22 :
    botB2ba1bba_evBoxOk 4 ⟨125, 129, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_23 :
    botB2ba1bba_evBoxOk 4 ⟨129, 133, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_24 :
    botB2ba1bba_evBoxOk 4 ⟨133, 137, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_25 :
    botB2ba1bba_evBoxOk 4 ⟨137, 141, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_26 :
    botB2ba1bba_evBoxOk 4 ⟨141, 145, 16, 18, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_27 :
    botB2ba1bba_evBoxOk 4 ⟨145, 153, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_28 :
    botB2ba1bba_evBoxOk 4 ⟨153, 161, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_29 :
    botB2ba1bba_evBoxOk 4 ⟨161, 169, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_30 :
    botB2ba1bba_evBoxOk 4 ⟨169, 177, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_31 :
    botB2ba1bba_evBoxOk 4 ⟨177, 185, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_32 :
    botB2ba1bba_evBoxOk 4 ⟨185, 193, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_33 :
    botB2ba1bba_evBoxOk 4 ⟨193, 209, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_34 :
    botB2ba1bba_evBoxOk 4 ⟨209, 225, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_35 :
    botB2ba1bba_evBoxOk 4 ⟨225, 241, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_36 :
    botB2ba1bba_evBoxOk 4 ⟨241, 257, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_37 :
    botB2ba1bba_evBoxOk 4 ⟨257, 273, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_38 :
    botB2ba1bba_evBoxOk 4 ⟨273, 289, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_39 :
    botB2ba1bba_evBoxOk 4 ⟨289, 305, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_40 :
    botB2ba1bba_evBoxOk 4 ⟨305, 337, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_41 :
    botB2ba1bba_evBoxOk 4 ⟨337, 369, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_42 :
    botB2ba1bba_evBoxOk 4 ⟨369, 401, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_43 :
    botB2ba1bba_evBoxOk 4 ⟨401, 433, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_44 :
    botB2ba1bba_evBoxOk 4 ⟨433, 465, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_45 :
    botB2ba1bba_evBoxOk 4 ⟨465, 497, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_46 :
    botB2ba1bba_evBoxOk 4 ⟨497, 529, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_47 :
    botB2ba1bba_evBoxOk 4 ⟨529, 593, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_48 :
    botB2ba1bba_evBoxOk 4 ⟨1186, 1297, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev4_49 :
    botB2ba1bba_evBoxOk 4 ⟨1297, 1408, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba1bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_m11 botB2ba1bba_m12 botB2ba1bba_m22
      botB2ba1bba_m11Col botB2ba1bba_m12Col botB2ba1bba_m22Col
      botB2ba1bba_hsI botB2ba1bba_hσI botB2ba1bba_heI
      4 44 1 5 1 botB2ba1bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev4_49 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_ev6_0 :
    botB2ba1bba_evBoxOk 6 ⟨56, 57, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_1 :
    botB2ba1bba_evBoxOk 6 ⟨57, 59, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_2 :
    botB2ba1bba_evBoxOk 6 ⟨59, 61, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_3 :
    botB2ba1bba_evBoxOk 6 ⟨61, 63, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_4 :
    botB2ba1bba_evBoxOk 6 ⟨63, 65, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_5 :
    botB2ba1bba_evBoxOk 6 ⟨65, 69, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_6 :
    botB2ba1bba_evBoxOk 6 ⟨69, 73, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_7 :
    botB2ba1bba_evBoxOk 6 ⟨73, 77, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_8 :
    botB2ba1bba_evBoxOk 6 ⟨77, 81, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_9 :
    botB2ba1bba_evBoxOk 6 ⟨81, 85, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_10 :
    botB2ba1bba_evBoxOk 6 ⟨85, 89, 8, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_11 :
    botB2ba1bba_evBoxOk 6 ⟨89, 93, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_12 :
    botB2ba1bba_evBoxOk 6 ⟨93, 97, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_13 :
    botB2ba1bba_evBoxOk 6 ⟨97, 105, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_14 :
    botB2ba1bba_evBoxOk 6 ⟨105, 113, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_15 :
    botB2ba1bba_evBoxOk 6 ⟨113, 121, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_16 :
    botB2ba1bba_evBoxOk 6 ⟨121, 129, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_17 :
    botB2ba1bba_evBoxOk 6 ⟨129, 137, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_18 :
    botB2ba1bba_evBoxOk 6 ⟨137, 145, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_19 :
    botB2ba1bba_evBoxOk 6 ⟨145, 153, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_20 :
    botB2ba1bba_evBoxOk 6 ⟨153, 169, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_21 :
    botB2ba1bba_evBoxOk 6 ⟨169, 185, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_22 :
    botB2ba1bba_evBoxOk 6 ⟨185, 201, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_23 :
    botB2ba1bba_evBoxOk 6 ⟨201, 217, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_24 :
    botB2ba1bba_evBoxOk 6 ⟨217, 233, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_25 :
    botB2ba1bba_evBoxOk 6 ⟨233, 249, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_26 :
    botB2ba1bba_evBoxOk 6 ⟨249, 265, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_27 :
    botB2ba1bba_evBoxOk 6 ⟨265, 297, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_28 :
    botB2ba1bba_evBoxOk 6 ⟨594, 649, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev6_29 :
    botB2ba1bba_evBoxOk 6 ⟨649, 704, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba1bba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_m11 botB2ba1bba_m12 botB2ba1bba_m22
      botB2ba1bba_m11Col botB2ba1bba_m12Col botB2ba1bba_m22Col
      botB2ba1bba_hsI botB2ba1bba_hσI botB2ba1bba_heI
      6 44 1 7 1 botB2ba1bba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev6_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_ev8_0 :
    botB2ba1bba_evBoxOk 8 ⟨36, 37, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_1 :
    botB2ba1bba_evBoxOk 8 ⟨37, 39, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_2 :
    botB2ba1bba_evBoxOk 8 ⟨39, 41, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_3 :
    botB2ba1bba_evBoxOk 8 ⟨41, 43, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_4 :
    botB2ba1bba_evBoxOk 8 ⟨43, 45, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_5 :
    botB2ba1bba_evBoxOk 8 ⟨45, 47, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_6 :
    botB2ba1bba_evBoxOk 8 ⟨47, 51, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_7 :
    botB2ba1bba_evBoxOk 8 ⟨51, 55, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_8 :
    botB2ba1bba_evBoxOk 8 ⟨55, 59, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_9 :
    botB2ba1bba_evBoxOk 8 ⟨59, 63, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_10 :
    botB2ba1bba_evBoxOk 8 ⟨63, 67, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_11 :
    botB2ba1bba_evBoxOk 8 ⟨67, 71, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_12 :
    botB2ba1bba_evBoxOk 8 ⟨71, 75, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_13 :
    botB2ba1bba_evBoxOk 8 ⟨75, 79, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_14 :
    botB2ba1bba_evBoxOk 8 ⟨79, 87, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_15 :
    botB2ba1bba_evBoxOk 8 ⟨87, 95, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_16 :
    botB2ba1bba_evBoxOk 8 ⟨95, 103, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_17 :
    botB2ba1bba_evBoxOk 8 ⟨103, 111, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_18 :
    botB2ba1bba_evBoxOk 8 ⟨111, 119, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_19 :
    botB2ba1bba_evBoxOk 8 ⟨119, 127, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_20 :
    botB2ba1bba_evBoxOk 8 ⟨127, 135, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_21 :
    botB2ba1bba_evBoxOk 8 ⟨135, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_22 :
    botB2ba1bba_evBoxOk 8 ⟨302, 327, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_ev8_23 :
    botB2ba1bba_evBoxOk 8 ⟨327, 352, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba1bba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_m11 botB2ba1bba_m12 botB2ba1bba_m22
      botB2ba1bba_m11Col botB2ba1bba_m12Col botB2ba1bba_m22Col
      botB2ba1bba_hsI botB2ba1bba_hσI botB2ba1bba_heI
      8 44 1 9 1 botB2ba1bba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_ev8_23 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
