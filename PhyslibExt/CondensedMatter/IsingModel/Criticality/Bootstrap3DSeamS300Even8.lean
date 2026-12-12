/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 8 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev16_0 :
    sms3_00_evBoxOk 16 ⟨136, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_1 :
    sms3_00_evBoxOk 16 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_2 :
    sms3_00_evBoxOk 16 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_3 :
    sms3_00_evBoxOk 16 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_4 :
    sms3_00_evBoxOk 16 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_5 :
    sms3_00_evBoxOk 16 ⟨145, 147, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_6 :
    sms3_00_evBoxOk 16 ⟨147, 149, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_7 :
    sms3_00_evBoxOk 16 ⟨149, 151, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_8 :
    sms3_00_evBoxOk 16 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_9 :
    sms3_00_evBoxOk 16 ⟨153, 155, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_10 :
    sms3_00_evBoxOk 16 ⟨155, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_11 :
    sms3_00_evBoxOk 16 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_12 :
    sms3_00_evBoxOk 16 ⟨159, 161, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_13 :
    sms3_00_evBoxOk 16 ⟨161, 163, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_14 :
    sms3_00_evBoxOk 16 ⟨163, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_15 :
    sms3_00_evBoxOk 16 ⟨165, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_16 :
    sms3_00_evBoxOk 16 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_17 :
    sms3_00_evBoxOk 16 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_18 :
    sms3_00_evBoxOk 16 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_19 :
    sms3_00_evBoxOk 16 ⟨173, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_20 :
    sms3_00_evBoxOk 16 ⟨175, 177, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_21 :
    sms3_00_evBoxOk 16 ⟨177, 179, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_22 :
    sms3_00_evBoxOk 16 ⟨179, 181, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_23 :
    sms3_00_evBoxOk 16 ⟨181, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_24 :
    sms3_00_evBoxOk 16 ⟨183, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_25 :
    sms3_00_evBoxOk 16 ⟨185, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_26 :
    sms3_00_evBoxOk 16 ⟨187, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_27 :
    sms3_00_evBoxOk 16 ⟨189, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_28 :
    sms3_00_evBoxOk 16 ⟨191, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_29 :
    sms3_00_evBoxOk 16 ⟨193, 195, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_30 :
    sms3_00_evBoxOk 16 ⟨195, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_31 :
    sms3_00_evBoxOk 16 ⟨197, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_32 :
    sms3_00_evBoxOk 16 ⟨199, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_33 :
    sms3_00_evBoxOk 16 ⟨201, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_34 :
    sms3_00_evBoxOk 16 ⟨203, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_35 :
    sms3_00_evBoxOk 16 ⟨205, 207, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_36 :
    sms3_00_evBoxOk 16 ⟨207, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_37 :
    sms3_00_evBoxOk 16 ⟨209, 211, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_38 :
    sms3_00_evBoxOk 16 ⟨211, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_39 :
    sms3_00_evBoxOk 16 ⟨213, 215, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_40 :
    sms3_00_evBoxOk 16 ⟨215, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_41 :
    sms3_00_evBoxOk 16 ⟨217, 219, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_42 :
    sms3_00_evBoxOk 16 ⟨219, 221, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_43 :
    sms3_00_evBoxOk 16 ⟨221, 223, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_44 :
    sms3_00_evBoxOk 16 ⟨223, 225, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_45 :
    sms3_00_evBoxOk 16 ⟨225, 227, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_46 :
    sms3_00_evBoxOk 16 ⟨227, 229, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_47 :
    sms3_00_evBoxOk 16 ⟨229, 231, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_48 :
    sms3_00_evBoxOk 16 ⟨231, 233, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_49 :
    sms3_00_evBoxOk 16 ⟨233, 235, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_50 :
    sms3_00_evBoxOk 16 ⟨235, 237, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_51 :
    sms3_00_evBoxOk 16 ⟨237, 239, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_52 :
    sms3_00_evBoxOk 16 ⟨239, 241, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_53 :
    sms3_00_evBoxOk 16 ⟨241, 245, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_54 :
    sms3_00_evBoxOk 16 ⟨245, 249, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_55 :
    sms3_00_evBoxOk 16 ⟨249, 253, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_56 :
    sms3_00_evBoxOk 16 ⟨253, 257, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_57 :
    sms3_00_evBoxOk 16 ⟨257, 261, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_58 :
    sms3_00_evBoxOk 16 ⟨261, 265, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_59 :
    sms3_00_evBoxOk 16 ⟨265, 269, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_60 :
    sms3_00_evBoxOk 16 ⟨269, 273, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_61 :
    sms3_00_evBoxOk 16 ⟨273, 277, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_62 :
    sms3_00_evBoxOk 16 ⟨277, 281, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_63 :
    sms3_00_evBoxOk 16 ⟨281, 285, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_64 :
    sms3_00_evBoxOk 16 ⟨285, 289, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_65 :
    sms3_00_evBoxOk 16 ⟨289, 293, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_66 :
    sms3_00_evBoxOk 16 ⟨293, 297, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_67 :
    sms3_00_evBoxOk 16 ⟨297, 301, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_68 :
    sms3_00_evBoxOk 16 ⟨301, 305, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_69 :
    sms3_00_evBoxOk 16 ⟨305, 309, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_70 :
    sms3_00_evBoxOk 16 ⟨309, 313, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_71 :
    sms3_00_evBoxOk 16 ⟨313, 317, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_72 :
    sms3_00_evBoxOk 16 ⟨317, 321, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_73 :
    sms3_00_evBoxOk 16 ⟨321, 329, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_74 :
    sms3_00_evBoxOk 16 ⟨329, 337, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_75 :
    sms3_00_evBoxOk 16 ⟨337, 345, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_76 :
    sms3_00_evBoxOk 16 ⟨345, 353, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_77 :
    sms3_00_evBoxOk 16 ⟨353, 361, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_78 :
    sms3_00_evBoxOk 16 ⟨361, 369, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_79 :
    sms3_00_evBoxOk 16 ⟨738, 753, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_80 :
    sms3_00_evBoxOk 16 ⟨753, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev16_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      16 48 1
      269 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      16 48 1
      17 1 (sms3_00_ev16_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_59 <|
  hr
private theorem sms3_00_ev16_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      16 48 1
      269 8 sms3_00_ev16_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev16_80 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      16 48 1
      17 1 sms3_00_ev16_boxes = true :=
  sms3_00_ev16_ok_s0 <|
  sms3_00_ev16_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
