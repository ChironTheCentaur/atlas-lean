/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Even Chunk 6 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_ev12_0 :
    b4_00ababa_evBoxOk 12 ⟨52, 53, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_1 :
    b4_00ababa_evBoxOk 12 ⟨53, 54, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_2 :
    b4_00ababa_evBoxOk 12 ⟨54, 55, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_3 :
    b4_00ababa_evBoxOk 12 ⟨55, 56, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_4 :
    b4_00ababa_evBoxOk 12 ⟨56, 57, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_5 :
    b4_00ababa_evBoxOk 12 ⟨57, 58, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_6 :
    b4_00ababa_evBoxOk 12 ⟨58, 59, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_7 :
    b4_00ababa_evBoxOk 12 ⟨59, 60, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_8 :
    b4_00ababa_evBoxOk 12 ⟨60, 61, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_9 :
    b4_00ababa_evBoxOk 12 ⟨61, 62, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_10 :
    b4_00ababa_evBoxOk 12 ⟨62, 63, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_11 :
    b4_00ababa_evBoxOk 12 ⟨63, 64, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_12 :
    b4_00ababa_evBoxOk 12 ⟨64, 65, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_13 :
    b4_00ababa_evBoxOk 12 ⟨65, 66, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_14 :
    b4_00ababa_evBoxOk 12 ⟨66, 67, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_15 :
    b4_00ababa_evBoxOk 12 ⟨67, 68, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_16 :
    b4_00ababa_evBoxOk 12 ⟨34, 35, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_17 :
    b4_00ababa_evBoxOk 12 ⟨35, 36, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_18 :
    b4_00ababa_evBoxOk 12 ⟨36, 37, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_19 :
    b4_00ababa_evBoxOk 12 ⟨37, 38, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_20 :
    b4_00ababa_evBoxOk 12 ⟨38, 39, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_21 :
    b4_00ababa_evBoxOk 12 ⟨39, 40, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_22 :
    b4_00ababa_evBoxOk 12 ⟨40, 41, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_23 :
    b4_00ababa_evBoxOk 12 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_24 :
    b4_00ababa_evBoxOk 12 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_25 :
    b4_00ababa_evBoxOk 12 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_26 :
    b4_00ababa_evBoxOk 12 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_27 :
    b4_00ababa_evBoxOk 12 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_28 :
    b4_00ababa_evBoxOk 12 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_29 :
    b4_00ababa_evBoxOk 12 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_30 :
    b4_00ababa_evBoxOk 12 ⟨48, 49, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_31 :
    b4_00ababa_evBoxOk 12 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_32 :
    b4_00ababa_evBoxOk 12 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_33 :
    b4_00ababa_evBoxOk 12 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_34 :
    b4_00ababa_evBoxOk 12 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_35 :
    b4_00ababa_evBoxOk 12 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_36 :
    b4_00ababa_evBoxOk 12 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_37 :
    b4_00ababa_evBoxOk 12 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_38 :
    b4_00ababa_evBoxOk 12 ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_39 :
    b4_00ababa_evBoxOk 12 ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_40 :
    b4_00ababa_evBoxOk 12 ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_41 :
    b4_00ababa_evBoxOk 12 ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_42 :
    b4_00ababa_evBoxOk 12 ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_43 :
    b4_00ababa_evBoxOk 12 ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_44 :
    b4_00ababa_evBoxOk 12 ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_45 :
    b4_00ababa_evBoxOk 12 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_46 :
    b4_00ababa_evBoxOk 12 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_47 :
    b4_00ababa_evBoxOk 12 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_48 :
    b4_00ababa_evBoxOk 12 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_49 :
    b4_00ababa_evBoxOk 12 ⟨39, 40, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_50 :
    b4_00ababa_evBoxOk 12 ⟨40, 41, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_51 :
    b4_00ababa_evBoxOk 12 ⟨41, 42, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_52 :
    b4_00ababa_evBoxOk 12 ⟨42, 43, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_53 :
    b4_00ababa_evBoxOk 12 ⟨43, 45, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_54 :
    b4_00ababa_evBoxOk 12 ⟨90, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev12_55 :
    b4_00ababa_evBoxOk 12 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      12 48 1 13 1 b4_00ababa_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev12_55 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
