/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.501875, 0.5030] x [1.1185, 1.1290]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm1Cap03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap03_ev6_0 :
    lm1Cap03_evBoxOk 6 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_1 :
    lm1Cap03_evBoxOk 6 ⟨113, 114, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_2 :
    lm1Cap03_evBoxOk 6 ⟨114, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_3 :
    lm1Cap03_evBoxOk 6 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_4 :
    lm1Cap03_evBoxOk 6 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_5 :
    lm1Cap03_evBoxOk 6 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_6 :
    lm1Cap03_evBoxOk 6 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_7 :
    lm1Cap03_evBoxOk 6 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_8 :
    lm1Cap03_evBoxOk 6 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_9 :
    lm1Cap03_evBoxOk 6 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_10 :
    lm1Cap03_evBoxOk 6 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_11 :
    lm1Cap03_evBoxOk 6 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_12 :
    lm1Cap03_evBoxOk 6 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_13 :
    lm1Cap03_evBoxOk 6 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_14 :
    lm1Cap03_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_15 :
    lm1Cap03_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_16 :
    lm1Cap03_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_17 :
    lm1Cap03_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_18 :
    lm1Cap03_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_19 :
    lm1Cap03_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_20 :
    lm1Cap03_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_21 :
    lm1Cap03_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_22 :
    lm1Cap03_evBoxOk 6 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_23 :
    lm1Cap03_evBoxOk 6 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_24 :
    lm1Cap03_evBoxOk 6 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_25 :
    lm1Cap03_evBoxOk 6 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_26 :
    lm1Cap03_evBoxOk 6 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_27 :
    lm1Cap03_evBoxOk 6 ⟨139, 140, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_28 :
    lm1Cap03_evBoxOk 6 ⟨140, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_29 :
    lm1Cap03_evBoxOk 6 ⟨141, 142, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_30 :
    lm1Cap03_evBoxOk 6 ⟨142, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_31 :
    lm1Cap03_evBoxOk 6 ⟨143, 144, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_32 :
    lm1Cap03_evBoxOk 6 ⟨144, 145, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_33 :
    lm1Cap03_evBoxOk 6 ⟨145, 147, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_34 :
    lm1Cap03_evBoxOk 6 ⟨147, 149, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_35 :
    lm1Cap03_evBoxOk 6 ⟨149, 151, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_36 :
    lm1Cap03_evBoxOk 6 ⟨151, 153, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_37 :
    lm1Cap03_evBoxOk 6 ⟨153, 155, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_38 :
    lm1Cap03_evBoxOk 6 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_39 :
    lm1Cap03_evBoxOk 6 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_40 :
    lm1Cap03_evBoxOk 6 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_41 :
    lm1Cap03_evBoxOk 6 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_42 :
    lm1Cap03_evBoxOk 6 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_43 :
    lm1Cap03_evBoxOk 6 ⟨165, 167, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_44 :
    lm1Cap03_evBoxOk 6 ⟨167, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_45 :
    lm1Cap03_evBoxOk 6 ⟨169, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_46 :
    lm1Cap03_evBoxOk 6 ⟨171, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_47 :
    lm1Cap03_evBoxOk 6 ⟨173, 177, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_48 :
    lm1Cap03_evBoxOk 6 ⟨177, 181, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_49 :
    lm1Cap03_evBoxOk 6 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_50 :
    lm1Cap03_evBoxOk 6 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_51 :
    lm1Cap03_evBoxOk 6 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_52 :
    lm1Cap03_evBoxOk 6 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_53 :
    lm1Cap03_evBoxOk 6 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_54 :
    lm1Cap03_evBoxOk 6 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_55 :
    lm1Cap03_evBoxOk 6 ⟨205, 209, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_56 :
    lm1Cap03_evBoxOk 6 ⟨209, 213, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_57 :
    lm1Cap03_evBoxOk 6 ⟨213, 217, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_58 :
    lm1Cap03_evBoxOk 6 ⟨217, 221, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_59 :
    lm1Cap03_evBoxOk 6 ⟨221, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_60 :
    lm1Cap03_evBoxOk 6 ⟨225, 233, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_61 :
    lm1Cap03_evBoxOk 6 ⟨233, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_62 :
    lm1Cap03_evBoxOk 6 ⟨241, 249, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_63 :
    lm1Cap03_evBoxOk 6 ⟨249, 257, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_64 :
    lm1Cap03_evBoxOk 6 ⟨257, 265, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_65 :
    lm1Cap03_evBoxOk 6 ⟨265, 273, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_66 :
    lm1Cap03_evBoxOk 6 ⟨273, 281, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_67 :
    lm1Cap03_evBoxOk 6 ⟨281, 289, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_68 :
    lm1Cap03_evBoxOk 6 ⟨289, 297, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_69 :
    lm1Cap03_evBoxOk 6 ⟨297, 305, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_70 :
    lm1Cap03_evBoxOk 6 ⟨305, 313, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_71 :
    lm1Cap03_evBoxOk 6 ⟨313, 321, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_72 :
    lm1Cap03_evBoxOk 6 ⟨321, 329, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_73 :
    lm1Cap03_evBoxOk 6 ⟨329, 345, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_74 :
    lm1Cap03_evBoxOk 6 ⟨345, 361, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_75 :
    lm1Cap03_evBoxOk 6 ⟨361, 377, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_76 :
    lm1Cap03_evBoxOk 6 ⟨377, 393, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_77 :
    lm1Cap03_evBoxOk 6 ⟨393, 409, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_78 :
    lm1Cap03_evBoxOk 6 ⟨409, 425, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_79 :
    lm1Cap03_evBoxOk 6 ⟨425, 441, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_80 :
    lm1Cap03_evBoxOk 6 ⟨441, 457, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_81 :
    lm1Cap03_evBoxOk 6 ⟨457, 473, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_82 :
    lm1Cap03_evBoxOk 6 ⟨473, 489, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_83 :
    lm1Cap03_evBoxOk 6 ⟨489, 505, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_84 :
    lm1Cap03_evBoxOk 6 ⟨505, 521, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_85 :
    lm1Cap03_evBoxOk 6 ⟨521, 537, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_86 :
    lm1Cap03_evBoxOk 6 ⟨537, 553, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_87 :
    lm1Cap03_evBoxOk 6 ⟨553, 585, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_88 :
    lm1Cap03_evBoxOk 6 ⟨1170, 1225, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_89 :
    lm1Cap03_evBoxOk 6 ⟨1225, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      6 40 1
      225 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      6 40 1
      7 1 (lm1Cap03_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_59 <|
  hr
private theorem lm1Cap03_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      6 40 1
      225 16 lm1Cap03_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev6_89 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1Cap03_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      6 40 1
      7 1 lm1Cap03_ev6_boxes = true :=
  lm1Cap03_ev6_ok_s0 <|
  lm1Cap03_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
