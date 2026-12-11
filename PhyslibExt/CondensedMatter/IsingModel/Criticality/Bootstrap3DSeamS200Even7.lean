/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Even Chunk 7 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev14_0 :
    sms2_00_evBoxOk 14 ⟨120, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_1 :
    sms2_00_evBoxOk 14 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_2 :
    sms2_00_evBoxOk 14 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_3 :
    sms2_00_evBoxOk 14 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_4 :
    sms2_00_evBoxOk 14 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_5 :
    sms2_00_evBoxOk 14 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_6 :
    sms2_00_evBoxOk 14 ⟨126, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_7 :
    sms2_00_evBoxOk 14 ⟨127, 128, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_8 :
    sms2_00_evBoxOk 14 ⟨128, 129, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_9 :
    sms2_00_evBoxOk 14 ⟨129, 130, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_10 :
    sms2_00_evBoxOk 14 ⟨130, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_11 :
    sms2_00_evBoxOk 14 ⟨131, 133, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_12 :
    sms2_00_evBoxOk 14 ⟨133, 135, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_13 :
    sms2_00_evBoxOk 14 ⟨135, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_14 :
    sms2_00_evBoxOk 14 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_15 :
    sms2_00_evBoxOk 14 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_16 :
    sms2_00_evBoxOk 14 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_17 :
    sms2_00_evBoxOk 14 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_18 :
    sms2_00_evBoxOk 14 ⟨145, 147, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_19 :
    sms2_00_evBoxOk 14 ⟨147, 149, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_20 :
    sms2_00_evBoxOk 14 ⟨149, 151, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_21 :
    sms2_00_evBoxOk 14 ⟨151, 153, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_22 :
    sms2_00_evBoxOk 14 ⟨153, 155, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_23 :
    sms2_00_evBoxOk 14 ⟨155, 157, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_24 :
    sms2_00_evBoxOk 14 ⟨157, 159, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_25 :
    sms2_00_evBoxOk 14 ⟨159, 161, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_26 :
    sms2_00_evBoxOk 14 ⟨161, 163, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_27 :
    sms2_00_evBoxOk 14 ⟨163, 165, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_28 :
    sms2_00_evBoxOk 14 ⟨165, 167, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_29 :
    sms2_00_evBoxOk 14 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_30 :
    sms2_00_evBoxOk 14 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_31 :
    sms2_00_evBoxOk 14 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_32 :
    sms2_00_evBoxOk 14 ⟨173, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_33 :
    sms2_00_evBoxOk 14 ⟨175, 177, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_34 :
    sms2_00_evBoxOk 14 ⟨177, 179, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_35 :
    sms2_00_evBoxOk 14 ⟨179, 181, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_36 :
    sms2_00_evBoxOk 14 ⟨181, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_37 :
    sms2_00_evBoxOk 14 ⟨183, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_38 :
    sms2_00_evBoxOk 14 ⟨185, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_39 :
    sms2_00_evBoxOk 14 ⟨187, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_40 :
    sms2_00_evBoxOk 14 ⟨189, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_41 :
    sms2_00_evBoxOk 14 ⟨191, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_42 :
    sms2_00_evBoxOk 14 ⟨193, 195, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_43 :
    sms2_00_evBoxOk 14 ⟨195, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_44 :
    sms2_00_evBoxOk 14 ⟨197, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_45 :
    sms2_00_evBoxOk 14 ⟨199, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_46 :
    sms2_00_evBoxOk 14 ⟨201, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_47 :
    sms2_00_evBoxOk 14 ⟨203, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_48 :
    sms2_00_evBoxOk 14 ⟨205, 207, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_49 :
    sms2_00_evBoxOk 14 ⟨207, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_50 :
    sms2_00_evBoxOk 14 ⟨209, 211, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_51 :
    sms2_00_evBoxOk 14 ⟨211, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_52 :
    sms2_00_evBoxOk 14 ⟨213, 215, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_53 :
    sms2_00_evBoxOk 14 ⟨215, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_54 :
    sms2_00_evBoxOk 14 ⟨217, 219, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_55 :
    sms2_00_evBoxOk 14 ⟨219, 221, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_56 :
    sms2_00_evBoxOk 14 ⟨221, 223, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_57 :
    sms2_00_evBoxOk 14 ⟨223, 225, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_58 :
    sms2_00_evBoxOk 14 ⟨225, 227, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_59 :
    sms2_00_evBoxOk 14 ⟨227, 229, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_60 :
    sms2_00_evBoxOk 14 ⟨229, 233, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_61 :
    sms2_00_evBoxOk 14 ⟨233, 237, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_62 :
    sms2_00_evBoxOk 14 ⟨237, 241, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_63 :
    sms2_00_evBoxOk 14 ⟨241, 245, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_64 :
    sms2_00_evBoxOk 14 ⟨245, 249, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_65 :
    sms2_00_evBoxOk 14 ⟨249, 253, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_66 :
    sms2_00_evBoxOk 14 ⟨253, 257, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_67 :
    sms2_00_evBoxOk 14 ⟨257, 261, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_68 :
    sms2_00_evBoxOk 14 ⟨261, 265, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_69 :
    sms2_00_evBoxOk 14 ⟨265, 269, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_70 :
    sms2_00_evBoxOk 14 ⟨269, 273, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_71 :
    sms2_00_evBoxOk 14 ⟨273, 277, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_72 :
    sms2_00_evBoxOk 14 ⟨277, 281, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_73 :
    sms2_00_evBoxOk 14 ⟨281, 285, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_74 :
    sms2_00_evBoxOk 14 ⟨285, 289, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_75 :
    sms2_00_evBoxOk 14 ⟨289, 293, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_76 :
    sms2_00_evBoxOk 14 ⟨293, 297, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_77 :
    sms2_00_evBoxOk 14 ⟨297, 301, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_78 :
    sms2_00_evBoxOk 14 ⟨301, 305, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_79 :
    sms2_00_evBoxOk 14 ⟨305, 313, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_80 :
    sms2_00_evBoxOk 14 ⟨313, 321, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_81 :
    sms2_00_evBoxOk 14 ⟨321, 329, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_82 :
    sms2_00_evBoxOk 14 ⟨329, 337, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_83 :
    sms2_00_evBoxOk 14 ⟨337, 345, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_84 :
    sms2_00_evBoxOk 14 ⟨345, 353, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_85 :
    sms2_00_evBoxOk 14 ⟨353, 361, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_86 :
    sms2_00_evBoxOk 14 ⟨361, 369, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_87 :
    sms2_00_evBoxOk 14 ⟨738, 753, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_88 :
    sms2_00_evBoxOk 14 ⟨753, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev14_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      14 48 1
      229 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      14 48 1
      15 1 (sms2_00_ev14_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_59 <|
  hr
private theorem sms2_00_ev14_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      14 48 1
      229 8 sms2_00_ev14_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev14_88 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms2_00_ev14_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      14 48 1
      15 1 sms2_00_ev14_boxes = true :=
  sms2_00_ev14_ok_s0 <|
  sms2_00_ev14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
