/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09aaCore

/-!
# Mixed Even Chunk 7 for `[0.517,0.5184]x[1.254,1.2555]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..16]` for `b3a_09aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09aa_ev14_0 :
    b3a_09aa_evBoxOk 14 ⟨30, 31, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_1 :
    b3a_09aa_evBoxOk 14 ⟨31, 32, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_2 :
    b3a_09aa_evBoxOk 14 ⟨32, 33, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_3 :
    b3a_09aa_evBoxOk 14 ⟨33, 34, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_4 :
    b3a_09aa_evBoxOk 14 ⟨34, 35, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_5 :
    b3a_09aa_evBoxOk 14 ⟨35, 36, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_6 :
    b3a_09aa_evBoxOk 14 ⟨36, 37, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_7 :
    b3a_09aa_evBoxOk 14 ⟨37, 38, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_8 :
    b3a_09aa_evBoxOk 14 ⟨38, 39, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_9 :
    b3a_09aa_evBoxOk 14 ⟨39, 40, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_10 :
    b3a_09aa_evBoxOk 14 ⟨40, 41, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_11 :
    b3a_09aa_evBoxOk 14 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_12 :
    b3a_09aa_evBoxOk 14 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_13 :
    b3a_09aa_evBoxOk 14 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_14 :
    b3a_09aa_evBoxOk 14 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_15 :
    b3a_09aa_evBoxOk 14 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_16 :
    b3a_09aa_evBoxOk 14 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_17 :
    b3a_09aa_evBoxOk 14 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_18 :
    b3a_09aa_evBoxOk 14 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_19 :
    b3a_09aa_evBoxOk 14 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_20 :
    b3a_09aa_evBoxOk 14 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_21 :
    b3a_09aa_evBoxOk 14 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_22 :
    b3a_09aa_evBoxOk 14 ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_23 :
    b3a_09aa_evBoxOk 14 ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_24 :
    b3a_09aa_evBoxOk 14 ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_25 :
    b3a_09aa_evBoxOk 14 ⟨59, 61, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_26 :
    b3a_09aa_evBoxOk 14 ⟨61, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_27 :
    b3a_09aa_evBoxOk 14 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_28 :
    b3a_09aa_evBoxOk 14 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_29 :
    b3a_09aa_evBoxOk 14 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_30 :
    b3a_09aa_evBoxOk 14 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_31 :
    b3a_09aa_evBoxOk 14 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_32 :
    b3a_09aa_evBoxOk 14 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_33 :
    b3a_09aa_evBoxOk 14 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_34 :
    b3a_09aa_evBoxOk 14 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_35 :
    b3a_09aa_evBoxOk 14 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_36 :
    b3a_09aa_evBoxOk 14 ⟨81, 83, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_37 :
    b3a_09aa_evBoxOk 14 ⟨83, 85, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_38 :
    b3a_09aa_evBoxOk 14 ⟨85, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_39 :
    b3a_09aa_evBoxOk 14 ⟨178, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev14_40 :
    b3a_09aa_evBoxOk 14 ⟨185, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b3a_09aa_ev14_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09aa_m11 b3a_09aa_m12 b3a_09aa_m22
      b3a_09aa_m11Col b3a_09aa_m12Col b3a_09aa_m22Col
      b3a_09aa_hsI b3a_09aa_hσI b3a_09aa_heI
      14 48 1 15 1 b3a_09aa_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev14_40 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3a_09aa_ev16_0 :
    b3a_09aa_evBoxOk 16 ⟨34, 35, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_1 :
    b3a_09aa_evBoxOk 16 ⟨35, 36, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_2 :
    b3a_09aa_evBoxOk 16 ⟨36, 37, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_3 :
    b3a_09aa_evBoxOk 16 ⟨37, 38, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_4 :
    b3a_09aa_evBoxOk 16 ⟨38, 39, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_5 :
    b3a_09aa_evBoxOk 16 ⟨39, 40, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_6 :
    b3a_09aa_evBoxOk 16 ⟨40, 41, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_7 :
    b3a_09aa_evBoxOk 16 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_8 :
    b3a_09aa_evBoxOk 16 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_9 :
    b3a_09aa_evBoxOk 16 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_10 :
    b3a_09aa_evBoxOk 16 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_11 :
    b3a_09aa_evBoxOk 16 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_12 :
    b3a_09aa_evBoxOk 16 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_13 :
    b3a_09aa_evBoxOk 16 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_14 :
    b3a_09aa_evBoxOk 16 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_15 :
    b3a_09aa_evBoxOk 16 ⟨49, 50, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_16 :
    b3a_09aa_evBoxOk 16 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_17 :
    b3a_09aa_evBoxOk 16 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_18 :
    b3a_09aa_evBoxOk 16 ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_19 :
    b3a_09aa_evBoxOk 16 ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_20 :
    b3a_09aa_evBoxOk 16 ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_21 :
    b3a_09aa_evBoxOk 16 ⟨59, 61, 2, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_22 :
    b3a_09aa_evBoxOk 16 ⟨61, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_23 :
    b3a_09aa_evBoxOk 16 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_24 :
    b3a_09aa_evBoxOk 16 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_25 :
    b3a_09aa_evBoxOk 16 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_26 :
    b3a_09aa_evBoxOk 16 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_27 :
    b3a_09aa_evBoxOk 16 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_28 :
    b3a_09aa_evBoxOk 16 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_29 :
    b3a_09aa_evBoxOk 16 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_30 :
    b3a_09aa_evBoxOk 16 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_31 :
    b3a_09aa_evBoxOk 16 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_32 :
    b3a_09aa_evBoxOk 16 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_33 :
    b3a_09aa_evBoxOk 16 ⟨83, 85, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_34 :
    b3a_09aa_evBoxOk 16 ⟨85, 87, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_35 :
    b3a_09aa_evBoxOk 16 ⟨87, 91, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_36 :
    b3a_09aa_evBoxOk 16 ⟨182, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_09aa_ev16_37 :
    b3a_09aa_evBoxOk 16 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b3a_09aa_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09aa_m11 b3a_09aa_m12 b3a_09aa_m22
      b3a_09aa_m11Col b3a_09aa_m12Col b3a_09aa_m22Col
      b3a_09aa_hsI b3a_09aa_hσI b3a_09aa_heI
      16 48 1 17 1 b3a_09aa_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_09aa_ev16_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
