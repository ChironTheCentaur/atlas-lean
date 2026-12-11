/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 6 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev12_0 :
    hr2l_00_evBoxOk 12 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_1 :
    hr2l_00_evBoxOk 12 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_2 :
    hr2l_00_evBoxOk 12 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_3 :
    hr2l_00_evBoxOk 12 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_4 :
    hr2l_00_evBoxOk 12 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_5 :
    hr2l_00_evBoxOk 12 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_6 :
    hr2l_00_evBoxOk 12 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_7 :
    hr2l_00_evBoxOk 12 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_8 :
    hr2l_00_evBoxOk 12 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_9 :
    hr2l_00_evBoxOk 12 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_10 :
    hr2l_00_evBoxOk 12 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_11 :
    hr2l_00_evBoxOk 12 ⟨115, 116, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_12 :
    hr2l_00_evBoxOk 12 ⟨116, 117, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_13 :
    hr2l_00_evBoxOk 12 ⟨117, 118, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_14 :
    hr2l_00_evBoxOk 12 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_15 :
    hr2l_00_evBoxOk 12 ⟨119, 120, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_16 :
    hr2l_00_evBoxOk 12 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_17 :
    hr2l_00_evBoxOk 12 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_18 :
    hr2l_00_evBoxOk 12 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_19 :
    hr2l_00_evBoxOk 12 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_20 :
    hr2l_00_evBoxOk 12 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_21 :
    hr2l_00_evBoxOk 12 ⟨125, 127, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_22 :
    hr2l_00_evBoxOk 12 ⟨127, 129, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_23 :
    hr2l_00_evBoxOk 12 ⟨129, 131, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_24 :
    hr2l_00_evBoxOk 12 ⟨131, 133, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_25 :
    hr2l_00_evBoxOk 12 ⟨133, 135, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_26 :
    hr2l_00_evBoxOk 12 ⟨135, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_27 :
    hr2l_00_evBoxOk 12 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_28 :
    hr2l_00_evBoxOk 12 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_29 :
    hr2l_00_evBoxOk 12 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_30 :
    hr2l_00_evBoxOk 12 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_31 :
    hr2l_00_evBoxOk 12 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_32 :
    hr2l_00_evBoxOk 12 ⟨147, 149, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_33 :
    hr2l_00_evBoxOk 12 ⟨149, 151, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_34 :
    hr2l_00_evBoxOk 12 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_35 :
    hr2l_00_evBoxOk 12 ⟨153, 155, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_36 :
    hr2l_00_evBoxOk 12 ⟨155, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_37 :
    hr2l_00_evBoxOk 12 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_38 :
    hr2l_00_evBoxOk 12 ⟨159, 161, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_39 :
    hr2l_00_evBoxOk 12 ⟨161, 163, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_40 :
    hr2l_00_evBoxOk 12 ⟨163, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_41 :
    hr2l_00_evBoxOk 12 ⟨165, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_42 :
    hr2l_00_evBoxOk 12 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_43 :
    hr2l_00_evBoxOk 12 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_44 :
    hr2l_00_evBoxOk 12 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_45 :
    hr2l_00_evBoxOk 12 ⟨173, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_46 :
    hr2l_00_evBoxOk 12 ⟨175, 177, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_47 :
    hr2l_00_evBoxOk 12 ⟨177, 179, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_48 :
    hr2l_00_evBoxOk 12 ⟨179, 181, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_49 :
    hr2l_00_evBoxOk 12 ⟨181, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_50 :
    hr2l_00_evBoxOk 12 ⟨183, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_51 :
    hr2l_00_evBoxOk 12 ⟨185, 189, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_52 :
    hr2l_00_evBoxOk 12 ⟨189, 193, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_53 :
    hr2l_00_evBoxOk 12 ⟨193, 197, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_54 :
    hr2l_00_evBoxOk 12 ⟨197, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_55 :
    hr2l_00_evBoxOk 12 ⟨201, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_56 :
    hr2l_00_evBoxOk 12 ⟨205, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_57 :
    hr2l_00_evBoxOk 12 ⟨209, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_58 :
    hr2l_00_evBoxOk 12 ⟨213, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_59 :
    hr2l_00_evBoxOk 12 ⟨217, 221, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_60 :
    hr2l_00_evBoxOk 12 ⟨221, 225, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_61 :
    hr2l_00_evBoxOk 12 ⟨225, 229, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_62 :
    hr2l_00_evBoxOk 12 ⟨229, 233, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_63 :
    hr2l_00_evBoxOk 12 ⟨233, 237, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_64 :
    hr2l_00_evBoxOk 12 ⟨237, 241, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_65 :
    hr2l_00_evBoxOk 12 ⟨241, 245, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_66 :
    hr2l_00_evBoxOk 12 ⟨245, 249, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_67 :
    hr2l_00_evBoxOk 12 ⟨249, 253, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_68 :
    hr2l_00_evBoxOk 12 ⟨253, 261, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_69 :
    hr2l_00_evBoxOk 12 ⟨261, 269, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_70 :
    hr2l_00_evBoxOk 12 ⟨269, 277, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_71 :
    hr2l_00_evBoxOk 12 ⟨277, 285, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_72 :
    hr2l_00_evBoxOk 12 ⟨285, 293, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_73 :
    hr2l_00_evBoxOk 12 ⟨293, 301, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_74 :
    hr2l_00_evBoxOk 12 ⟨301, 309, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_75 :
    hr2l_00_evBoxOk 12 ⟨309, 317, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_76 :
    hr2l_00_evBoxOk 12 ⟨317, 325, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_77 :
    hr2l_00_evBoxOk 12 ⟨325, 333, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_78 :
    hr2l_00_evBoxOk 12 ⟨333, 341, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_79 :
    hr2l_00_evBoxOk 12 ⟨341, 349, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_80 :
    hr2l_00_evBoxOk 12 ⟨349, 357, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_81 :
    hr2l_00_evBoxOk 12 ⟨357, 365, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_82 :
    hr2l_00_evBoxOk 12 ⟨365, 373, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_83 :
    hr2l_00_evBoxOk 12 ⟨373, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      12 48 1
      221 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      12 48 1
      13 1 (hr2l_00_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_59 <|
  hr
private theorem hr2l_00_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      12 48 1
      221 8 hr2l_00_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev12_83 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem hr2l_00_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      12 48 1
      13 1 hr2l_00_ev12_boxes = true :=
  hr2l_00_ev12_ok_s0 <|
  hr2l_00_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
