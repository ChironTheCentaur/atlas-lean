/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo30Core

/-!
# Mixed Even Chunk 4 for `[0.508,0.509]x[1.165,1.1725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m4lo_30` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_30_ev8_0 :
    m4lo_30_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_1 :
    m4lo_30_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_2 :
    m4lo_30_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_3 :
    m4lo_30_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_4 :
    m4lo_30_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_5 :
    m4lo_30_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_6 :
    m4lo_30_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_7 :
    m4lo_30_evBoxOk 8 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_8 :
    m4lo_30_evBoxOk 8 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_9 :
    m4lo_30_evBoxOk 8 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_10 :
    m4lo_30_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_11 :
    m4lo_30_evBoxOk 8 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_12 :
    m4lo_30_evBoxOk 8 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_13 :
    m4lo_30_evBoxOk 8 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_14 :
    m4lo_30_evBoxOk 8 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_15 :
    m4lo_30_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_16 :
    m4lo_30_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_17 :
    m4lo_30_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_18 :
    m4lo_30_evBoxOk 8 ⟨45, 46, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_19 :
    m4lo_30_evBoxOk 8 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_20 :
    m4lo_30_evBoxOk 8 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_21 :
    m4lo_30_evBoxOk 8 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_22 :
    m4lo_30_evBoxOk 8 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_23 :
    m4lo_30_evBoxOk 8 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_24 :
    m4lo_30_evBoxOk 8 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_25 :
    m4lo_30_evBoxOk 8 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_26 :
    m4lo_30_evBoxOk 8 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_27 :
    m4lo_30_evBoxOk 8 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_28 :
    m4lo_30_evBoxOk 8 ⟨55, 57, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_29 :
    m4lo_30_evBoxOk 8 ⟨57, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_30 :
    m4lo_30_evBoxOk 8 ⟨59, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_31 :
    m4lo_30_evBoxOk 8 ⟨61, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_32 :
    m4lo_30_evBoxOk 8 ⟨63, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_33 :
    m4lo_30_evBoxOk 8 ⟨65, 67, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_34 :
    m4lo_30_evBoxOk 8 ⟨67, 69, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_35 :
    m4lo_30_evBoxOk 8 ⟨69, 71, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_36 :
    m4lo_30_evBoxOk 8 ⟨71, 73, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_37 :
    m4lo_30_evBoxOk 8 ⟨73, 75, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_38 :
    m4lo_30_evBoxOk 8 ⟨75, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_39 :
    m4lo_30_evBoxOk 8 ⟨77, 79, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_40 :
    m4lo_30_evBoxOk 8 ⟨79, 81, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_41 :
    m4lo_30_evBoxOk 8 ⟨81, 83, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_42 :
    m4lo_30_evBoxOk 8 ⟨83, 87, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_43 :
    m4lo_30_evBoxOk 8 ⟨87, 91, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_44 :
    m4lo_30_evBoxOk 8 ⟨91, 95, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_45 :
    m4lo_30_evBoxOk 8 ⟨95, 99, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_46 :
    m4lo_30_evBoxOk 8 ⟨99, 103, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_47 :
    m4lo_30_evBoxOk 8 ⟨103, 107, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_48 :
    m4lo_30_evBoxOk 8 ⟨107, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_49 :
    m4lo_30_evBoxOk 8 ⟨111, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_50 :
    m4lo_30_evBoxOk 8 ⟨115, 119, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_51 :
    m4lo_30_evBoxOk 8 ⟨119, 123, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_52 :
    m4lo_30_evBoxOk 8 ⟨123, 127, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_53 :
    m4lo_30_evBoxOk 8 ⟨127, 131, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_54 :
    m4lo_30_evBoxOk 8 ⟨131, 135, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_55 :
    m4lo_30_evBoxOk 8 ⟨135, 139, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_56 :
    m4lo_30_evBoxOk 8 ⟨139, 143, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_57 :
    m4lo_30_evBoxOk 8 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_58 :
    m4lo_30_evBoxOk 8 ⟨147, 155, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_30_ev8_59 :
    m4lo_30_evBoxOk 8 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m4lo_30_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_30_m11 m4lo_30_m12 m4lo_30_m22
      m4lo_30_m11Col m4lo_30_m12Col m4lo_30_m22Col
      m4lo_30_hsI m4lo_30_hσI m4lo_30_heI
      8 40 1 9 1 m4lo_30_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_30_ev8_59 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
