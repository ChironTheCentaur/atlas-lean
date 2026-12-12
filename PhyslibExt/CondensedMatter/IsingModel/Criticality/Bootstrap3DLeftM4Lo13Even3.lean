/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo13Core

/-!
# Mixed Even Chunk 3 for `[0.506,0.507]x[1.2475,1.255]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4lo_13` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_13_ev6_0 :
    m4lo_13_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_1 :
    m4lo_13_evBoxOk 6 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_2 :
    m4lo_13_evBoxOk 6 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_3 :
    m4lo_13_evBoxOk 6 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_4 :
    m4lo_13_evBoxOk 6 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_5 :
    m4lo_13_evBoxOk 6 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_6 :
    m4lo_13_evBoxOk 6 ⟨117, 118, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_7 :
    m4lo_13_evBoxOk 6 ⟨118, 119, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_8 :
    m4lo_13_evBoxOk 6 ⟨119, 120, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_9 :
    m4lo_13_evBoxOk 6 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_10 :
    m4lo_13_evBoxOk 6 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_11 :
    m4lo_13_evBoxOk 6 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_12 :
    m4lo_13_evBoxOk 6 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_13 :
    m4lo_13_evBoxOk 6 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_14 :
    m4lo_13_evBoxOk 6 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_15 :
    m4lo_13_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_16 :
    m4lo_13_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_17 :
    m4lo_13_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_18 :
    m4lo_13_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_19 :
    m4lo_13_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_20 :
    m4lo_13_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_21 :
    m4lo_13_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_22 :
    m4lo_13_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_23 :
    m4lo_13_evBoxOk 6 ⟨134, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_24 :
    m4lo_13_evBoxOk 6 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_25 :
    m4lo_13_evBoxOk 6 ⟨136, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_26 :
    m4lo_13_evBoxOk 6 ⟨137, 138, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_27 :
    m4lo_13_evBoxOk 6 ⟨138, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_28 :
    m4lo_13_evBoxOk 6 ⟨139, 141, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_29 :
    m4lo_13_evBoxOk 6 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_30 :
    m4lo_13_evBoxOk 6 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_31 :
    m4lo_13_evBoxOk 6 ⟨145, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_32 :
    m4lo_13_evBoxOk 6 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_33 :
    m4lo_13_evBoxOk 6 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_34 :
    m4lo_13_evBoxOk 6 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_35 :
    m4lo_13_evBoxOk 6 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_36 :
    m4lo_13_evBoxOk 6 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_37 :
    m4lo_13_evBoxOk 6 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_38 :
    m4lo_13_evBoxOk 6 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_39 :
    m4lo_13_evBoxOk 6 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_40 :
    m4lo_13_evBoxOk 6 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_41 :
    m4lo_13_evBoxOk 6 ⟨165, 169, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_42 :
    m4lo_13_evBoxOk 6 ⟨169, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_43 :
    m4lo_13_evBoxOk 6 ⟨173, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_44 :
    m4lo_13_evBoxOk 6 ⟨177, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_45 :
    m4lo_13_evBoxOk 6 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_46 :
    m4lo_13_evBoxOk 6 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_47 :
    m4lo_13_evBoxOk 6 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_48 :
    m4lo_13_evBoxOk 6 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_49 :
    m4lo_13_evBoxOk 6 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_50 :
    m4lo_13_evBoxOk 6 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_51 :
    m4lo_13_evBoxOk 6 ⟨205, 209, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_52 :
    m4lo_13_evBoxOk 6 ⟨209, 213, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_53 :
    m4lo_13_evBoxOk 6 ⟨213, 217, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_54 :
    m4lo_13_evBoxOk 6 ⟨217, 225, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_55 :
    m4lo_13_evBoxOk 6 ⟨225, 233, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_56 :
    m4lo_13_evBoxOk 6 ⟨233, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_57 :
    m4lo_13_evBoxOk 6 ⟨241, 249, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_58 :
    m4lo_13_evBoxOk 6 ⟨249, 257, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_59 :
    m4lo_13_evBoxOk 6 ⟨257, 265, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_60 :
    m4lo_13_evBoxOk 6 ⟨265, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_61 :
    m4lo_13_evBoxOk 6 ⟨273, 281, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_62 :
    m4lo_13_evBoxOk 6 ⟨281, 289, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_63 :
    m4lo_13_evBoxOk 6 ⟨289, 297, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_64 :
    m4lo_13_evBoxOk 6 ⟨297, 305, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_65 :
    m4lo_13_evBoxOk 6 ⟨305, 313, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_66 :
    m4lo_13_evBoxOk 6 ⟨313, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_67 :
    m4lo_13_evBoxOk 6 ⟨321, 329, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_68 :
    m4lo_13_evBoxOk 6 ⟨329, 337, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_69 :
    m4lo_13_evBoxOk 6 ⟨337, 353, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_70 :
    m4lo_13_evBoxOk 6 ⟨353, 369, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_71 :
    m4lo_13_evBoxOk 6 ⟨369, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_72 :
    m4lo_13_evBoxOk 6 ⟨385, 401, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_73 :
    m4lo_13_evBoxOk 6 ⟨401, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_74 :
    m4lo_13_evBoxOk 6 ⟨417, 433, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_75 :
    m4lo_13_evBoxOk 6 ⟨433, 449, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_76 :
    m4lo_13_evBoxOk 6 ⟨449, 465, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_77 :
    m4lo_13_evBoxOk 6 ⟨465, 481, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_78 :
    m4lo_13_evBoxOk 6 ⟨481, 497, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_79 :
    m4lo_13_evBoxOk 6 ⟨497, 513, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_80 :
    m4lo_13_evBoxOk 6 ⟨513, 529, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_81 :
    m4lo_13_evBoxOk 6 ⟨529, 545, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_82 :
    m4lo_13_evBoxOk 6 ⟨545, 561, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_83 :
    m4lo_13_evBoxOk 6 ⟨561, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_84 :
    m4lo_13_evBoxOk 6 ⟨577, 593, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_85 :
    m4lo_13_evBoxOk 6 ⟨593, 609, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_86 :
    m4lo_13_evBoxOk 6 ⟨609, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      6 40 1
      265 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      6 40 1
      7 1 (m4lo_13_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_59 <|
  hr
private theorem m4lo_13_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      6 40 1
      265 16 m4lo_13_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev6_86 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_13_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      6 40 1
      7 1 m4lo_13_ev6_boxes = true :=
  m4lo_13_ev6_ok_s0 <|
  m4lo_13_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
