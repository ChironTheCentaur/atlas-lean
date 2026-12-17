/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Even Chunk 8 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..26]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_ev18_0 :
    b4_00ababa_evBoxOk 18 ⟨38, 39, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_1 :
    b4_00ababa_evBoxOk 18 ⟨39, 40, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_2 :
    b4_00ababa_evBoxOk 18 ⟨40, 41, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_3 :
    b4_00ababa_evBoxOk 18 ⟨41, 42, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_4 :
    b4_00ababa_evBoxOk 18 ⟨42, 43, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_5 :
    b4_00ababa_evBoxOk 18 ⟨43, 44, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_6 :
    b4_00ababa_evBoxOk 18 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_7 :
    b4_00ababa_evBoxOk 18 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_8 :
    b4_00ababa_evBoxOk 18 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_9 :
    b4_00ababa_evBoxOk 18 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_10 :
    b4_00ababa_evBoxOk 18 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_11 :
    b4_00ababa_evBoxOk 18 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_12 :
    b4_00ababa_evBoxOk 18 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_13 :
    b4_00ababa_evBoxOk 18 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_14 :
    b4_00ababa_evBoxOk 18 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_15 :
    b4_00ababa_evBoxOk 18 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_16 :
    b4_00ababa_evBoxOk 18 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_17 :
    b4_00ababa_evBoxOk 18 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_18 :
    b4_00ababa_evBoxOk 18 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_19 :
    b4_00ababa_evBoxOk 18 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_20 :
    b4_00ababa_evBoxOk 18 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_21 :
    b4_00ababa_evBoxOk 18 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_22 :
    b4_00ababa_evBoxOk 18 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_23 :
    b4_00ababa_evBoxOk 18 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_24 :
    b4_00ababa_evBoxOk 18 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_25 :
    b4_00ababa_evBoxOk 18 ⟨63, 65, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_26 :
    b4_00ababa_evBoxOk 18 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_27 :
    b4_00ababa_evBoxOk 18 ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_28 :
    b4_00ababa_evBoxOk 18 ⟨69, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_29 :
    b4_00ababa_evBoxOk 18 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_30 :
    b4_00ababa_evBoxOk 18 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_31 :
    b4_00ababa_evBoxOk 18 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_32 :
    b4_00ababa_evBoxOk 18 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_33 :
    b4_00ababa_evBoxOk 18 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_34 :
    b4_00ababa_evBoxOk 18 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_35 :
    b4_00ababa_evBoxOk 18 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_36 :
    b4_00ababa_evBoxOk 18 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_37 :
    b4_00ababa_evBoxOk 18 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_38 :
    b4_00ababa_evBoxOk 18 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_39 :
    b4_00ababa_evBoxOk 18 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev18_40 :
    b4_00ababa_evBoxOk 18 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      18 48 1 19 1 b4_00ababa_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev18_40 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_00ababa_ev20_0 :
    b4_00ababa_evBoxOk 20 ⟨42, 43, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_1 :
    b4_00ababa_evBoxOk 20 ⟨43, 44, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_2 :
    b4_00ababa_evBoxOk 20 ⟨44, 45, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_3 :
    b4_00ababa_evBoxOk 20 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_4 :
    b4_00ababa_evBoxOk 20 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_5 :
    b4_00ababa_evBoxOk 20 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_6 :
    b4_00ababa_evBoxOk 20 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_7 :
    b4_00ababa_evBoxOk 20 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_8 :
    b4_00ababa_evBoxOk 20 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_9 :
    b4_00ababa_evBoxOk 20 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_10 :
    b4_00ababa_evBoxOk 20 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_11 :
    b4_00ababa_evBoxOk 20 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_12 :
    b4_00ababa_evBoxOk 20 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_13 :
    b4_00ababa_evBoxOk 20 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_14 :
    b4_00ababa_evBoxOk 20 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_15 :
    b4_00ababa_evBoxOk 20 ⟨57, 59, 2, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_16 :
    b4_00ababa_evBoxOk 20 ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_17 :
    b4_00ababa_evBoxOk 20 ⟨61, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_18 :
    b4_00ababa_evBoxOk 20 ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_19 :
    b4_00ababa_evBoxOk 20 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_20 :
    b4_00ababa_evBoxOk 20 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_21 :
    b4_00ababa_evBoxOk 20 ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_22 :
    b4_00ababa_evBoxOk 20 ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_23 :
    b4_00ababa_evBoxOk 20 ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_24 :
    b4_00ababa_evBoxOk 20 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_25 :
    b4_00ababa_evBoxOk 20 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_26 :
    b4_00ababa_evBoxOk 20 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_27 :
    b4_00ababa_evBoxOk 20 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_28 :
    b4_00ababa_evBoxOk 20 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_29 :
    b4_00ababa_evBoxOk 20 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_30 :
    b4_00ababa_evBoxOk 20 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_31 :
    b4_00ababa_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_32 :
    b4_00ababa_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev20_33 :
    b4_00ababa_evBoxOk 20 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      20 48 1 21 1 b4_00ababa_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev20_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_00ababa_ev22_0 :
    b4_00ababa_evBoxOk 22 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_1 :
    b4_00ababa_evBoxOk 22 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_2 :
    b4_00ababa_evBoxOk 22 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_3 :
    b4_00ababa_evBoxOk 22 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_4 :
    b4_00ababa_evBoxOk 22 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_5 :
    b4_00ababa_evBoxOk 22 ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_6 :
    b4_00ababa_evBoxOk 22 ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_7 :
    b4_00ababa_evBoxOk 22 ⟨55, 57, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_8 :
    b4_00ababa_evBoxOk 22 ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_9 :
    b4_00ababa_evBoxOk 22 ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_10 :
    b4_00ababa_evBoxOk 22 ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_11 :
    b4_00ababa_evBoxOk 22 ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_12 :
    b4_00ababa_evBoxOk 22 ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_13 :
    b4_00ababa_evBoxOk 22 ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_14 :
    b4_00ababa_evBoxOk 22 ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_15 :
    b4_00ababa_evBoxOk 22 ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_16 :
    b4_00ababa_evBoxOk 22 ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_17 :
    b4_00ababa_evBoxOk 22 ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_18 :
    b4_00ababa_evBoxOk 22 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_19 :
    b4_00ababa_evBoxOk 22 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_20 :
    b4_00ababa_evBoxOk 22 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_21 :
    b4_00ababa_evBoxOk 22 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_22 :
    b4_00ababa_evBoxOk 22 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_23 :
    b4_00ababa_evBoxOk 22 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_24 :
    b4_00ababa_evBoxOk 22 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_25 :
    b4_00ababa_evBoxOk 22 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev22_26 :
    b4_00ababa_evBoxOk 22 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      22 48 1 23 1 b4_00ababa_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev22_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_00ababa_ev24_0 :
    b4_00ababa_evBoxOk 24 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_1 :
    b4_00ababa_evBoxOk 24 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_2 :
    b4_00ababa_evBoxOk 24 ⟨26, 27, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_3 :
    b4_00ababa_evBoxOk 24 ⟨27, 28, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_4 :
    b4_00ababa_evBoxOk 24 ⟨28, 29, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_5 :
    b4_00ababa_evBoxOk 24 ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_6 :
    b4_00ababa_evBoxOk 24 ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_7 :
    b4_00ababa_evBoxOk 24 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_8 :
    b4_00ababa_evBoxOk 24 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_9 :
    b4_00ababa_evBoxOk 24 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_10 :
    b4_00ababa_evBoxOk 24 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_11 :
    b4_00ababa_evBoxOk 24 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_12 :
    b4_00ababa_evBoxOk 24 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_13 :
    b4_00ababa_evBoxOk 24 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_14 :
    b4_00ababa_evBoxOk 24 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_15 :
    b4_00ababa_evBoxOk 24 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_16 :
    b4_00ababa_evBoxOk 24 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_17 :
    b4_00ababa_evBoxOk 24 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_18 :
    b4_00ababa_evBoxOk 24 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_19 :
    b4_00ababa_evBoxOk 24 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_20 :
    b4_00ababa_evBoxOk 24 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_21 :
    b4_00ababa_evBoxOk 24 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_22 :
    b4_00ababa_evBoxOk 24 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev24_23 :
    b4_00ababa_evBoxOk 24 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      24 48 1 25 1 b4_00ababa_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev24_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_00ababa_ev26_0 :
    b4_00ababa_evBoxOk 26 ⟨27, 28, 1, 11, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_1 :
    b4_00ababa_evBoxOk 26 ⟨28, 29, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_2 :
    b4_00ababa_evBoxOk 26 ⟨29, 30, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_3 :
    b4_00ababa_evBoxOk 26 ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_4 :
    b4_00ababa_evBoxOk 26 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_5 :
    b4_00ababa_evBoxOk 26 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_6 :
    b4_00ababa_evBoxOk 26 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_7 :
    b4_00ababa_evBoxOk 26 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_8 :
    b4_00ababa_evBoxOk 26 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_9 :
    b4_00ababa_evBoxOk 26 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_10 :
    b4_00ababa_evBoxOk 26 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_11 :
    b4_00ababa_evBoxOk 26 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_12 :
    b4_00ababa_evBoxOk 26 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_13 :
    b4_00ababa_evBoxOk 26 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_14 :
    b4_00ababa_evBoxOk 26 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_15 :
    b4_00ababa_evBoxOk 26 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_16 :
    b4_00ababa_evBoxOk 26 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_17 :
    b4_00ababa_evBoxOk 26 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_18 :
    b4_00ababa_evBoxOk 26 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_19 :
    b4_00ababa_evBoxOk 26 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev26_20 :
    b4_00ababa_evBoxOk 26 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      26 48 1 27 1 b4_00ababa_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev26_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
