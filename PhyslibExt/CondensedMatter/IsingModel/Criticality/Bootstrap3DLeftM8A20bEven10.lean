/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A20bCore

/-!
# Mixed Even Chunk 10 for `[0.516,0.517]x[1.2225,1.225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `m8a_20b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_20b_ev20_0 :
    m8a_20b_evBoxOk 20 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_1 :
    m8a_20b_evBoxOk 20 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_2 :
    m8a_20b_evBoxOk 20 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_3 :
    m8a_20b_evBoxOk 20 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_4 :
    m8a_20b_evBoxOk 20 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_5 :
    m8a_20b_evBoxOk 20 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_6 :
    m8a_20b_evBoxOk 20 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_7 :
    m8a_20b_evBoxOk 20 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_8 :
    m8a_20b_evBoxOk 20 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_9 :
    m8a_20b_evBoxOk 20 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_10 :
    m8a_20b_evBoxOk 20 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_11 :
    m8a_20b_evBoxOk 20 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_12 :
    m8a_20b_evBoxOk 20 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_13 :
    m8a_20b_evBoxOk 20 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_14 :
    m8a_20b_evBoxOk 20 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_15 :
    m8a_20b_evBoxOk 20 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_16 :
    m8a_20b_evBoxOk 20 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_17 :
    m8a_20b_evBoxOk 20 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_18 :
    m8a_20b_evBoxOk 20 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_19 :
    m8a_20b_evBoxOk 20 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_20 :
    m8a_20b_evBoxOk 20 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_21 :
    m8a_20b_evBoxOk 20 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_22 :
    m8a_20b_evBoxOk 20 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_23 :
    m8a_20b_evBoxOk 20 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_24 :
    m8a_20b_evBoxOk 20 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_25 :
    m8a_20b_evBoxOk 20 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_26 :
    m8a_20b_evBoxOk 20 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_27 :
    m8a_20b_evBoxOk 20 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_28 :
    m8a_20b_evBoxOk 20 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_29 :
    m8a_20b_evBoxOk 20 ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_30 :
    m8a_20b_evBoxOk 20 ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_31 :
    m8a_20b_evBoxOk 20 ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_32 :
    m8a_20b_evBoxOk 20 ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_33 :
    m8a_20b_evBoxOk 20 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_34 :
    m8a_20b_evBoxOk 20 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_35 :
    m8a_20b_evBoxOk 20 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_36 :
    m8a_20b_evBoxOk 20 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_37 :
    m8a_20b_evBoxOk 20 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_38 :
    m8a_20b_evBoxOk 20 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_20b_ev20_39 :
    m8a_20b_evBoxOk 20 ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m8a_20b_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_20b_m11 m8a_20b_m12 m8a_20b_m22
      m8a_20b_m11Col m8a_20b_m12Col m8a_20b_m22Col
      m8a_20b_hsI m8a_20b_hσI m8a_20b_heI
      20 48 1 21 1 m8a_20b_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_20b_ev20_39 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
