/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Even Continuum Chunk 9 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..20]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_ev18_0 :
    lm207ba_evBoxOk 18 ⟨38, 39, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_1 :
    lm207ba_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_2 :
    lm207ba_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_3 :
    lm207ba_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_4 :
    lm207ba_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_5 :
    lm207ba_evBoxOk 18 ⟨86, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_6 :
    lm207ba_evBoxOk 18 ⟨87, 88, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_7 :
    lm207ba_evBoxOk 18 ⟨88, 89, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_8 :
    lm207ba_evBoxOk 18 ⟨89, 90, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_9 :
    lm207ba_evBoxOk 18 ⟨90, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_10 :
    lm207ba_evBoxOk 18 ⟨91, 92, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_11 :
    lm207ba_evBoxOk 18 ⟨92, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_12 :
    lm207ba_evBoxOk 18 ⟨93, 94, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_13 :
    lm207ba_evBoxOk 18 ⟨94, 95, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_14 :
    lm207ba_evBoxOk 18 ⟨95, 97, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_15 :
    lm207ba_evBoxOk 18 ⟨97, 99, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_16 :
    lm207ba_evBoxOk 18 ⟨99, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_17 :
    lm207ba_evBoxOk 18 ⟨101, 103, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_18 :
    lm207ba_evBoxOk 18 ⟨103, 105, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_19 :
    lm207ba_evBoxOk 18 ⟨105, 107, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_20 :
    lm207ba_evBoxOk 18 ⟨107, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_21 :
    lm207ba_evBoxOk 18 ⟨109, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_22 :
    lm207ba_evBoxOk 18 ⟨111, 115, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_23 :
    lm207ba_evBoxOk 18 ⟨115, 119, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_24 :
    lm207ba_evBoxOk 18 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_25 :
    lm207ba_evBoxOk 18 ⟨123, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_26 :
    lm207ba_evBoxOk 18 ⟨127, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_27 :
    lm207ba_evBoxOk 18 ⟨131, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_28 :
    lm207ba_evBoxOk 18 ⟨135, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_29 :
    lm207ba_evBoxOk 18 ⟨139, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_30 :
    lm207ba_evBoxOk 18 ⟨143, 147, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_31 :
    lm207ba_evBoxOk 18 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_32 :
    lm207ba_evBoxOk 18 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev18_33 :
    lm207ba_evBoxOk 18 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm207ba_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_m11 lm207ba_m12 lm207ba_m22
      lm207ba_m11Col lm207ba_m12Col lm207ba_m22Col
      lm207ba_hsI lm207ba_hσI lm207ba_heI
      18 40 1 19 1 lm207ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev18_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm207ba_ev20_0 :
    lm207ba_evBoxOk 20 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_1 :
    lm207ba_evBoxOk 20 ⟨43, 44, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_2 :
    lm207ba_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_3 :
    lm207ba_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_4 :
    lm207ba_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_5 :
    lm207ba_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_6 :
    lm207ba_evBoxOk 20 ⟨48, 49, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_7 :
    lm207ba_evBoxOk 20 ⟨98, 99, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_8 :
    lm207ba_evBoxOk 20 ⟨99, 100, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_9 :
    lm207ba_evBoxOk 20 ⟨100, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_10 :
    lm207ba_evBoxOk 20 ⟨101, 102, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_11 :
    lm207ba_evBoxOk 20 ⟨51, 52, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_12 :
    lm207ba_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_13 :
    lm207ba_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_14 :
    lm207ba_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_15 :
    lm207ba_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_16 :
    lm207ba_evBoxOk 20 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_17 :
    lm207ba_evBoxOk 20 ⟨57, 58, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_18 :
    lm207ba_evBoxOk 20 ⟨58, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_19 :
    lm207ba_evBoxOk 20 ⟨59, 61, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_20 :
    lm207ba_evBoxOk 20 ⟨61, 63, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_21 :
    lm207ba_evBoxOk 20 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_22 :
    lm207ba_evBoxOk 20 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_23 :
    lm207ba_evBoxOk 20 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_24 :
    lm207ba_evBoxOk 20 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_25 :
    lm207ba_evBoxOk 20 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_26 :
    lm207ba_evBoxOk 20 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_27 :
    lm207ba_evBoxOk 20 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev20_28 :
    lm207ba_evBoxOk 20 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm207ba_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_m11 lm207ba_m12 lm207ba_m22
      lm207ba_m11Col lm207ba_m12Col lm207ba_m22Col
      lm207ba_hsI lm207ba_hσI lm207ba_heI
      20 40 1 21 1 lm207ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev20_28 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
