/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A14bCore

/-!
# Mixed Even Chunk 12 for `[0.515,0.516]x[1.2725,1.275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..30]` for `m8a_14b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_14b_ev26_0 :
    m8a_14b_evBoxOk 26 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_1 :
    m8a_14b_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_2 :
    m8a_14b_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_3 :
    m8a_14b_evBoxOk 26 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_4 :
    m8a_14b_evBoxOk 26 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_5 :
    m8a_14b_evBoxOk 26 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_6 :
    m8a_14b_evBoxOk 26 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_7 :
    m8a_14b_evBoxOk 26 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_8 :
    m8a_14b_evBoxOk 26 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_9 :
    m8a_14b_evBoxOk 26 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_10 :
    m8a_14b_evBoxOk 26 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_11 :
    m8a_14b_evBoxOk 26 ⟨65, 67, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_12 :
    m8a_14b_evBoxOk 26 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_13 :
    m8a_14b_evBoxOk 26 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_14 :
    m8a_14b_evBoxOk 26 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_15 :
    m8a_14b_evBoxOk 26 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_16 :
    m8a_14b_evBoxOk 26 ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_17 :
    m8a_14b_evBoxOk 26 ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_18 :
    m8a_14b_evBoxOk 26 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_19 :
    m8a_14b_evBoxOk 26 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_20 :
    m8a_14b_evBoxOk 26 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_21 :
    m8a_14b_evBoxOk 26 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_22 :
    m8a_14b_evBoxOk 26 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_23 :
    m8a_14b_evBoxOk 26 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_24 :
    m8a_14b_evBoxOk 26 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_25 :
    m8a_14b_evBoxOk 26 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev26_26 :
    m8a_14b_evBoxOk 26 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m8a_14b_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14b_m11 m8a_14b_m12 m8a_14b_m22
      m8a_14b_m11Col m8a_14b_m12Col m8a_14b_m22Col
      m8a_14b_hsI m8a_14b_hσI m8a_14b_heI
      26 48 1 27 1 m8a_14b_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev26_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_14b_ev28_0 :
    m8a_14b_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_1 :
    m8a_14b_evBoxOk 28 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_2 :
    m8a_14b_evBoxOk 28 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_3 :
    m8a_14b_evBoxOk 28 ⟨61, 63, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_4 :
    m8a_14b_evBoxOk 28 ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_5 :
    m8a_14b_evBoxOk 28 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_6 :
    m8a_14b_evBoxOk 28 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_7 :
    m8a_14b_evBoxOk 28 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_8 :
    m8a_14b_evBoxOk 28 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_9 :
    m8a_14b_evBoxOk 28 ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_10 :
    m8a_14b_evBoxOk 28 ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_11 :
    m8a_14b_evBoxOk 28 ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_12 :
    m8a_14b_evBoxOk 28 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_13 :
    m8a_14b_evBoxOk 28 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_14 :
    m8a_14b_evBoxOk 28 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_15 :
    m8a_14b_evBoxOk 28 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_16 :
    m8a_14b_evBoxOk 28 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_17 :
    m8a_14b_evBoxOk 28 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_18 :
    m8a_14b_evBoxOk 28 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_19 :
    m8a_14b_evBoxOk 28 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev28_20 :
    m8a_14b_evBoxOk 28 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m8a_14b_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14b_m11 m8a_14b_m12 m8a_14b_m22
      m8a_14b_m11Col m8a_14b_m12Col m8a_14b_m22Col
      m8a_14b_hsI m8a_14b_hσI m8a_14b_heI
      28 48 1 29 1 m8a_14b_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev28_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8a_14b_ev30_0 :
    m8a_14b_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_1 :
    m8a_14b_evBoxOk 30 ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_2 :
    m8a_14b_evBoxOk 30 ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_3 :
    m8a_14b_evBoxOk 30 ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_4 :
    m8a_14b_evBoxOk 30 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_5 :
    m8a_14b_evBoxOk 30 ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_6 :
    m8a_14b_evBoxOk 30 ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_7 :
    m8a_14b_evBoxOk 30 ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_8 :
    m8a_14b_evBoxOk 30 ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_9 :
    m8a_14b_evBoxOk 30 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_10 :
    m8a_14b_evBoxOk 30 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_11 :
    m8a_14b_evBoxOk 30 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_12 :
    m8a_14b_evBoxOk 30 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_13 :
    m8a_14b_evBoxOk 30 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_14 :
    m8a_14b_evBoxOk 30 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_15 :
    m8a_14b_evBoxOk 30 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_16 :
    m8a_14b_evBoxOk 30 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8a_14b_ev30_17 :
    m8a_14b_evBoxOk 30 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m8a_14b_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14b_m11 m8a_14b_m12 m8a_14b_m22
      m8a_14b_m11Col m8a_14b_m12Col m8a_14b_m22Col
      m8a_14b_hsI m8a_14b_hσI m8a_14b_heI
      30 48 1 31 1 m8a_14b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14b_ev30_17 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
