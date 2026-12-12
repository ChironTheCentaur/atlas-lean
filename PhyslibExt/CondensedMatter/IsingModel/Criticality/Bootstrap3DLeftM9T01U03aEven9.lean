/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03aCore

/-!
# Mixed Even Chunk 9 for `[0.516,0.5165]x[1.3855,1.386]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..20]` for `m9t01u_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03a_ev18_0 :
    m9t01u_03a_evBoxOk 18 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_1 :
    m9t01u_03a_evBoxOk 18 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_2 :
    m9t01u_03a_evBoxOk 18 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_3 :
    m9t01u_03a_evBoxOk 18 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_4 :
    m9t01u_03a_evBoxOk 18 ⟨80, 81, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_5 :
    m9t01u_03a_evBoxOk 18 ⟨81, 82, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_6 :
    m9t01u_03a_evBoxOk 18 ⟨82, 83, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_7 :
    m9t01u_03a_evBoxOk 18 ⟨83, 84, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_8 :
    m9t01u_03a_evBoxOk 18 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_9 :
    m9t01u_03a_evBoxOk 18 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_10 :
    m9t01u_03a_evBoxOk 18 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_11 :
    m9t01u_03a_evBoxOk 18 ⟨87, 89, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_12 :
    m9t01u_03a_evBoxOk 18 ⟨89, 91, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_13 :
    m9t01u_03a_evBoxOk 18 ⟨91, 93, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_14 :
    m9t01u_03a_evBoxOk 18 ⟨93, 95, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_15 :
    m9t01u_03a_evBoxOk 18 ⟨95, 97, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_16 :
    m9t01u_03a_evBoxOk 18 ⟨97, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_17 :
    m9t01u_03a_evBoxOk 18 ⟨99, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_18 :
    m9t01u_03a_evBoxOk 18 ⟨101, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_19 :
    m9t01u_03a_evBoxOk 18 ⟨103, 105, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_20 :
    m9t01u_03a_evBoxOk 18 ⟨105, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_21 :
    m9t01u_03a_evBoxOk 18 ⟨107, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_22 :
    m9t01u_03a_evBoxOk 18 ⟨109, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_23 :
    m9t01u_03a_evBoxOk 18 ⟨111, 113, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_24 :
    m9t01u_03a_evBoxOk 18 ⟨113, 115, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_25 :
    m9t01u_03a_evBoxOk 18 ⟨115, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_26 :
    m9t01u_03a_evBoxOk 18 ⟨117, 119, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_27 :
    m9t01u_03a_evBoxOk 18 ⟨119, 121, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_28 :
    m9t01u_03a_evBoxOk 18 ⟨121, 123, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_29 :
    m9t01u_03a_evBoxOk 18 ⟨123, 125, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_30 :
    m9t01u_03a_evBoxOk 18 ⟨125, 127, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_31 :
    m9t01u_03a_evBoxOk 18 ⟨127, 129, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_32 :
    m9t01u_03a_evBoxOk 18 ⟨129, 131, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_33 :
    m9t01u_03a_evBoxOk 18 ⟨131, 133, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_34 :
    m9t01u_03a_evBoxOk 18 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_35 :
    m9t01u_03a_evBoxOk 18 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_36 :
    m9t01u_03a_evBoxOk 18 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_37 :
    m9t01u_03a_evBoxOk 18 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_38 :
    m9t01u_03a_evBoxOk 18 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_39 :
    m9t01u_03a_evBoxOk 18 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_40 :
    m9t01u_03a_evBoxOk 18 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_41 :
    m9t01u_03a_evBoxOk 18 ⟨147, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_42 :
    m9t01u_03a_evBoxOk 18 ⟨149, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_43 :
    m9t01u_03a_evBoxOk 18 ⟨151, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_44 :
    m9t01u_03a_evBoxOk 18 ⟨153, 155, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_45 :
    m9t01u_03a_evBoxOk 18 ⟨155, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_46 :
    m9t01u_03a_evBoxOk 18 ⟨157, 161, 4, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_47 :
    m9t01u_03a_evBoxOk 18 ⟨161, 165, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_48 :
    m9t01u_03a_evBoxOk 18 ⟨165, 169, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_49 :
    m9t01u_03a_evBoxOk 18 ⟨169, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_50 :
    m9t01u_03a_evBoxOk 18 ⟨173, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_51 :
    m9t01u_03a_evBoxOk 18 ⟨177, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_52 :
    m9t01u_03a_evBoxOk 18 ⟨181, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_53 :
    m9t01u_03a_evBoxOk 18 ⟨370, 377, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev18_54 :
    m9t01u_03a_evBoxOk 18 ⟨377, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t01u_03a_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      18 48 1 19 1 m9t01u_03a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev18_54 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t01u_03a_ev20_0 :
    m9t01u_03a_evBoxOk 20 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_1 :
    m9t01u_03a_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_2 :
    m9t01u_03a_evBoxOk 20 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_3 :
    m9t01u_03a_evBoxOk 20 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_4 :
    m9t01u_03a_evBoxOk 20 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_5 :
    m9t01u_03a_evBoxOk 20 ⟨89, 91, 4, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_6 :
    m9t01u_03a_evBoxOk 20 ⟨91, 93, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_7 :
    m9t01u_03a_evBoxOk 20 ⟨93, 95, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_8 :
    m9t01u_03a_evBoxOk 20 ⟨95, 97, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_9 :
    m9t01u_03a_evBoxOk 20 ⟨97, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_10 :
    m9t01u_03a_evBoxOk 20 ⟨99, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_11 :
    m9t01u_03a_evBoxOk 20 ⟨101, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_12 :
    m9t01u_03a_evBoxOk 20 ⟨103, 105, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_13 :
    m9t01u_03a_evBoxOk 20 ⟨105, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_14 :
    m9t01u_03a_evBoxOk 20 ⟨107, 109, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_15 :
    m9t01u_03a_evBoxOk 20 ⟨109, 111, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_16 :
    m9t01u_03a_evBoxOk 20 ⟨111, 113, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_17 :
    m9t01u_03a_evBoxOk 20 ⟨113, 115, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_18 :
    m9t01u_03a_evBoxOk 20 ⟨115, 117, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_19 :
    m9t01u_03a_evBoxOk 20 ⟨117, 119, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_20 :
    m9t01u_03a_evBoxOk 20 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_21 :
    m9t01u_03a_evBoxOk 20 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_22 :
    m9t01u_03a_evBoxOk 20 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_23 :
    m9t01u_03a_evBoxOk 20 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_24 :
    m9t01u_03a_evBoxOk 20 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_25 :
    m9t01u_03a_evBoxOk 20 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_26 :
    m9t01u_03a_evBoxOk 20 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_27 :
    m9t01u_03a_evBoxOk 20 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_28 :
    m9t01u_03a_evBoxOk 20 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_29 :
    m9t01u_03a_evBoxOk 20 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_30 :
    m9t01u_03a_evBoxOk 20 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_31 :
    m9t01u_03a_evBoxOk 20 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_32 :
    m9t01u_03a_evBoxOk 20 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_33 :
    m9t01u_03a_evBoxOk 20 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_34 :
    m9t01u_03a_evBoxOk 20 ⟨147, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_35 :
    m9t01u_03a_evBoxOk 20 ⟨149, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_36 :
    m9t01u_03a_evBoxOk 20 ⟨151, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_37 :
    m9t01u_03a_evBoxOk 20 ⟨153, 155, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_38 :
    m9t01u_03a_evBoxOk 20 ⟨155, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_39 :
    m9t01u_03a_evBoxOk 20 ⟨157, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_40 :
    m9t01u_03a_evBoxOk 20 ⟨159, 161, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_41 :
    m9t01u_03a_evBoxOk 20 ⟨161, 163, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_42 :
    m9t01u_03a_evBoxOk 20 ⟨163, 167, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_43 :
    m9t01u_03a_evBoxOk 20 ⟨167, 171, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_44 :
    m9t01u_03a_evBoxOk 20 ⟨171, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_45 :
    m9t01u_03a_evBoxOk 20 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_46 :
    m9t01u_03a_evBoxOk 20 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_47 :
    m9t01u_03a_evBoxOk 20 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev20_48 :
    m9t01u_03a_evBoxOk 20 ⟨187, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9t01u_03a_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      20 48 1 21 1 m9t01u_03a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev20_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
