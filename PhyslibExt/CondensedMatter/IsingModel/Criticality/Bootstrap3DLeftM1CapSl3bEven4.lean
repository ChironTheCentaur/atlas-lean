/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore

/-!
# Mixed Even Continuum Chunk 4 for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_ev8_0 :
    lm1CapSl3b_evBoxOk 8 ⟨36, 37, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_1 :
    lm1CapSl3b_evBoxOk 8 ⟨37, 38, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_2 :
    lm1CapSl3b_evBoxOk 8 ⟨38, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_3 :
    lm1CapSl3b_evBoxOk 8 ⟨39, 40, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_4 :
    lm1CapSl3b_evBoxOk 8 ⟨40, 41, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_5 :
    lm1CapSl3b_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_6 :
    lm1CapSl3b_evBoxOk 8 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_7 :
    lm1CapSl3b_evBoxOk 8 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_8 :
    lm1CapSl3b_evBoxOk 8 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_9 :
    lm1CapSl3b_evBoxOk 8 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_10 :
    lm1CapSl3b_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_11 :
    lm1CapSl3b_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_12 :
    lm1CapSl3b_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_13 :
    lm1CapSl3b_evBoxOk 8 ⟨90, 91, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_14 :
    lm1CapSl3b_evBoxOk 8 ⟨91, 92, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_15 :
    lm1CapSl3b_evBoxOk 8 ⟨92, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_16 :
    lm1CapSl3b_evBoxOk 8 ⟨93, 94, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_17 :
    lm1CapSl3b_evBoxOk 8 ⟨94, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_18 :
    lm1CapSl3b_evBoxOk 8 ⟨95, 96, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_19 :
    lm1CapSl3b_evBoxOk 8 ⟨96, 97, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_20 :
    lm1CapSl3b_evBoxOk 8 ⟨97, 98, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_21 :
    lm1CapSl3b_evBoxOk 8 ⟨98, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_22 :
    lm1CapSl3b_evBoxOk 8 ⟨99, 100, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_23 :
    lm1CapSl3b_evBoxOk 8 ⟨50, 51, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_24 :
    lm1CapSl3b_evBoxOk 8 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_25 :
    lm1CapSl3b_evBoxOk 8 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_26 :
    lm1CapSl3b_evBoxOk 8 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_27 :
    lm1CapSl3b_evBoxOk 8 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_28 :
    lm1CapSl3b_evBoxOk 8 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_29 :
    lm1CapSl3b_evBoxOk 8 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_30 :
    lm1CapSl3b_evBoxOk 8 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_31 :
    lm1CapSl3b_evBoxOk 8 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_32 :
    lm1CapSl3b_evBoxOk 8 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_33 :
    lm1CapSl3b_evBoxOk 8 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_34 :
    lm1CapSl3b_evBoxOk 8 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_35 :
    lm1CapSl3b_evBoxOk 8 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_36 :
    lm1CapSl3b_evBoxOk 8 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_37 :
    lm1CapSl3b_evBoxOk 8 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_38 :
    lm1CapSl3b_evBoxOk 8 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_39 :
    lm1CapSl3b_evBoxOk 8 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_40 :
    lm1CapSl3b_evBoxOk 8 ⟨37, 38, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_41 :
    lm1CapSl3b_evBoxOk 8 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_42 :
    lm1CapSl3b_evBoxOk 8 ⟨39, 40, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_43 :
    lm1CapSl3b_evBoxOk 8 ⟨40, 41, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_44 :
    lm1CapSl3b_evBoxOk 8 ⟨41, 42, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_45 :
    lm1CapSl3b_evBoxOk 8 ⟨42, 43, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_46 :
    lm1CapSl3b_evBoxOk 8 ⟨43, 45, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_47 :
    lm1CapSl3b_evBoxOk 8 ⟨45, 47, 2, 9, 5, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_48 :
    lm1CapSl3b_evBoxOk 8 ⟨47, 49, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_49 :
    lm1CapSl3b_evBoxOk 8 ⟨49, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_50 :
    lm1CapSl3b_evBoxOk 8 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_51 :
    lm1CapSl3b_evBoxOk 8 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_52 :
    lm1CapSl3b_evBoxOk 8 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_53 :
    lm1CapSl3b_evBoxOk 8 ⟨57, 59, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_54 :
    lm1CapSl3b_evBoxOk 8 ⟨59, 61, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_55 :
    lm1CapSl3b_evBoxOk 8 ⟨61, 63, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_56 :
    lm1CapSl3b_evBoxOk 8 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_57 :
    lm1CapSl3b_evBoxOk 8 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_58 :
    lm1CapSl3b_evBoxOk 8 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_59 :
    lm1CapSl3b_evBoxOk 8 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_60 :
    lm1CapSl3b_evBoxOk 8 ⟨71, 75, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_61 :
    lm1CapSl3b_evBoxOk 8 ⟨150, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev8_62 :
    lm1CapSl3b_evBoxOk 8 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3b_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      8 40 1 9 1 lm1CapSl3b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev8_62 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
