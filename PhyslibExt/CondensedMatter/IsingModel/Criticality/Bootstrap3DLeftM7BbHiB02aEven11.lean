/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02aCore

/-!
# Mixed Even Chunk 11 for `[0.512,0.5135]x[1.37625,1.378125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..22]` for `m7bbhb_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02a_ev22_0 :
    m7bbhb_02a_evBoxOk 22 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_1 :
    m7bbhb_02a_evBoxOk 22 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_2 :
    m7bbhb_02a_evBoxOk 22 ⟨47, 48, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_3 :
    m7bbhb_02a_evBoxOk 22 ⟨48, 49, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_4 :
    m7bbhb_02a_evBoxOk 22 ⟨49, 50, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_5 :
    m7bbhb_02a_evBoxOk 22 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_6 :
    m7bbhb_02a_evBoxOk 22 ⟨51, 52, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_7 :
    m7bbhb_02a_evBoxOk 22 ⟨52, 53, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_8 :
    m7bbhb_02a_evBoxOk 22 ⟨53, 54, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_9 :
    m7bbhb_02a_evBoxOk 22 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_10 :
    m7bbhb_02a_evBoxOk 22 ⟨55, 56, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_11 :
    m7bbhb_02a_evBoxOk 22 ⟨56, 57, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_12 :
    m7bbhb_02a_evBoxOk 22 ⟨57, 58, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_13 :
    m7bbhb_02a_evBoxOk 22 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_14 :
    m7bbhb_02a_evBoxOk 22 ⟨59, 60, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_15 :
    m7bbhb_02a_evBoxOk 22 ⟨60, 61, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_16 :
    m7bbhb_02a_evBoxOk 22 ⟨61, 62, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_17 :
    m7bbhb_02a_evBoxOk 22 ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_18 :
    m7bbhb_02a_evBoxOk 22 ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_19 :
    m7bbhb_02a_evBoxOk 22 ⟨64, 65, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_20 :
    m7bbhb_02a_evBoxOk 22 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_21 :
    m7bbhb_02a_evBoxOk 22 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_22 :
    m7bbhb_02a_evBoxOk 22 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_23 :
    m7bbhb_02a_evBoxOk 22 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_24 :
    m7bbhb_02a_evBoxOk 22 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_25 :
    m7bbhb_02a_evBoxOk 22 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_26 :
    m7bbhb_02a_evBoxOk 22 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_27 :
    m7bbhb_02a_evBoxOk 22 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_28 :
    m7bbhb_02a_evBoxOk 22 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_29 :
    m7bbhb_02a_evBoxOk 22 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_30 :
    m7bbhb_02a_evBoxOk 22 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_31 :
    m7bbhb_02a_evBoxOk 22 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_32 :
    m7bbhb_02a_evBoxOk 22 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_33 :
    m7bbhb_02a_evBoxOk 22 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_34 :
    m7bbhb_02a_evBoxOk 22 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_35 :
    m7bbhb_02a_evBoxOk 22 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_36 :
    m7bbhb_02a_evBoxOk 22 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_37 :
    m7bbhb_02a_evBoxOk 22 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_38 :
    m7bbhb_02a_evBoxOk 22 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_39 :
    m7bbhb_02a_evBoxOk 22 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_40 :
    m7bbhb_02a_evBoxOk 22 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_41 :
    m7bbhb_02a_evBoxOk 22 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_42 :
    m7bbhb_02a_evBoxOk 22 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_43 :
    m7bbhb_02a_evBoxOk 22 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_44 :
    m7bbhb_02a_evBoxOk 22 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_45 :
    m7bbhb_02a_evBoxOk 22 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_46 :
    m7bbhb_02a_evBoxOk 22 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_47 :
    m7bbhb_02a_evBoxOk 22 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_ev22_48 :
    m7bbhb_02a_evBoxOk 22 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbhb_02a_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_m11 m7bbhb_02a_m12 m7bbhb_02a_m22
      m7bbhb_02a_m11Col m7bbhb_02a_m12Col m7bbhb_02a_m22Col
      m7bbhb_02a_hsI m7bbhb_02a_hσI m7bbhb_02a_heI
      22 48 1 23 1 m7bbhb_02a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_ev22_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
