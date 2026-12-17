/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03bCore

/-!
# Mixed Even Chunk 5 for `[0.517,0.5184]x[1.221,1.224]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `b3a_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_03b_ev10_0 :
    b3a_03b_evBoxOk 10 ⟨88, 89, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_1 :
    b3a_03b_evBoxOk 10 ⟨89, 90, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_2 :
    b3a_03b_evBoxOk 10 ⟨90, 91, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_3 :
    b3a_03b_evBoxOk 10 ⟨91, 92, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_4 :
    b3a_03b_evBoxOk 10 ⟨92, 93, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_5 :
    b3a_03b_evBoxOk 10 ⟨93, 94, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_6 :
    b3a_03b_evBoxOk 10 ⟨94, 95, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_7 :
    b3a_03b_evBoxOk 10 ⟨95, 96, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_8 :
    b3a_03b_evBoxOk 10 ⟨96, 97, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_9 :
    b3a_03b_evBoxOk 10 ⟨97, 98, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_10 :
    b3a_03b_evBoxOk 10 ⟨98, 99, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_11 :
    b3a_03b_evBoxOk 10 ⟨99, 100, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_12 :
    b3a_03b_evBoxOk 10 ⟨50, 51, 4, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_13 :
    b3a_03b_evBoxOk 10 ⟨51, 52, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_14 :
    b3a_03b_evBoxOk 10 ⟨52, 53, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_15 :
    b3a_03b_evBoxOk 10 ⟨53, 54, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_16 :
    b3a_03b_evBoxOk 10 ⟨54, 55, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_17 :
    b3a_03b_evBoxOk 10 ⟨55, 56, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_18 :
    b3a_03b_evBoxOk 10 ⟨56, 57, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_19 :
    b3a_03b_evBoxOk 10 ⟨57, 58, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_20 :
    b3a_03b_evBoxOk 10 ⟨58, 59, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_21 :
    b3a_03b_evBoxOk 10 ⟨59, 60, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_22 :
    b3a_03b_evBoxOk 10 ⟨60, 61, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_23 :
    b3a_03b_evBoxOk 10 ⟨61, 62, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_24 :
    b3a_03b_evBoxOk 10 ⟨62, 63, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_25 :
    b3a_03b_evBoxOk 10 ⟨63, 64, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_26 :
    b3a_03b_evBoxOk 10 ⟨64, 65, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_27 :
    b3a_03b_evBoxOk 10 ⟨65, 66, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_28 :
    b3a_03b_evBoxOk 10 ⟨33, 34, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_29 :
    b3a_03b_evBoxOk 10 ⟨34, 35, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_30 :
    b3a_03b_evBoxOk 10 ⟨35, 36, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_31 :
    b3a_03b_evBoxOk 10 ⟨36, 37, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_32 :
    b3a_03b_evBoxOk 10 ⟨37, 38, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_33 :
    b3a_03b_evBoxOk 10 ⟨38, 39, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_34 :
    b3a_03b_evBoxOk 10 ⟨39, 40, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_35 :
    b3a_03b_evBoxOk 10 ⟨40, 41, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_36 :
    b3a_03b_evBoxOk 10 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_37 :
    b3a_03b_evBoxOk 10 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_38 :
    b3a_03b_evBoxOk 10 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_39 :
    b3a_03b_evBoxOk 10 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_40 :
    b3a_03b_evBoxOk 10 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_41 :
    b3a_03b_evBoxOk 10 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_42 :
    b3a_03b_evBoxOk 10 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_43 :
    b3a_03b_evBoxOk 10 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_44 :
    b3a_03b_evBoxOk 10 ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_45 :
    b3a_03b_evBoxOk 10 ⟨51, 53, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_46 :
    b3a_03b_evBoxOk 10 ⟨53, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_47 :
    b3a_03b_evBoxOk 10 ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_48 :
    b3a_03b_evBoxOk 10 ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_49 :
    b3a_03b_evBoxOk 10 ⟨59, 61, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_50 :
    b3a_03b_evBoxOk 10 ⟨61, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_51 :
    b3a_03b_evBoxOk 10 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_52 :
    b3a_03b_evBoxOk 10 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_53 :
    b3a_03b_evBoxOk 10 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_54 :
    b3a_03b_evBoxOk 10 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_55 :
    b3a_03b_evBoxOk 10 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_56 :
    b3a_03b_evBoxOk 10 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_57 :
    b3a_03b_evBoxOk 10 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_58 :
    b3a_03b_evBoxOk 10 ⟨77, 79, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_59 :
    b3a_03b_evBoxOk 10 ⟨79, 81, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_60 :
    b3a_03b_evBoxOk 10 ⟨81, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_61 :
    b3a_03b_evBoxOk 10 ⟨85, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_62 :
    b3a_03b_evBoxOk 10 ⟨178, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_03b_ev10_63 :
    b3a_03b_evBoxOk 10 ⟨185, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b3a_03b_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_m11 b3a_03b_m12 b3a_03b_m22
      b3a_03b_m11Col b3a_03b_m12Col b3a_03b_m22Col
      b3a_03b_hsI b3a_03b_hσI b3a_03b_heI
      10 48 1 11 1 b3a_03b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_03b_ev10_63 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
