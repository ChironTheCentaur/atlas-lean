/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_ev6_0 :
    lm212_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_1 :
    lm212_evBoxOk 6 ⟨225, 227, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_2 :
    lm212_evBoxOk 6 ⟨227, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_3 :
    lm212_evBoxOk 6 ⟨229, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_4 :
    lm212_evBoxOk 6 ⟨231, 233, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_5 :
    lm212_evBoxOk 6 ⟨233, 235, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_6 :
    lm212_evBoxOk 6 ⟨235, 237, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_7 :
    lm212_evBoxOk 6 ⟨237, 239, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_8 :
    lm212_evBoxOk 6 ⟨239, 241, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_9 :
    lm212_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_10 :
    lm212_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_11 :
    lm212_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_12 :
    lm212_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_13 :
    lm212_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_14 :
    lm212_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_15 :
    lm212_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_16 :
    lm212_evBoxOk 6 ⟨255, 257, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_17 :
    lm212_evBoxOk 6 ⟨257, 259, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_18 :
    lm212_evBoxOk 6 ⟨259, 261, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_19 :
    lm212_evBoxOk 6 ⟨261, 263, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_20 :
    lm212_evBoxOk 6 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_21 :
    lm212_evBoxOk 6 ⟨265, 269, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_22 :
    lm212_evBoxOk 6 ⟨269, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_23 :
    lm212_evBoxOk 6 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_24 :
    lm212_evBoxOk 6 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_25 :
    lm212_evBoxOk 6 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_26 :
    lm212_evBoxOk 6 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_27 :
    lm212_evBoxOk 6 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_28 :
    lm212_evBoxOk 6 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_29 :
    lm212_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_30 :
    lm212_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_31 :
    lm212_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_32 :
    lm212_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_33 :
    lm212_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_34 :
    lm212_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_35 :
    lm212_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_36 :
    lm212_evBoxOk 6 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_37 :
    lm212_evBoxOk 6 ⟨329, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_38 :
    lm212_evBoxOk 6 ⟨333, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_39 :
    lm212_evBoxOk 6 ⟨337, 345, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_40 :
    lm212_evBoxOk 6 ⟨345, 353, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_41 :
    lm212_evBoxOk 6 ⟨353, 361, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_42 :
    lm212_evBoxOk 6 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_43 :
    lm212_evBoxOk 6 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_44 :
    lm212_evBoxOk 6 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_45 :
    lm212_evBoxOk 6 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_46 :
    lm212_evBoxOk 6 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_47 :
    lm212_evBoxOk 6 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_48 :
    lm212_evBoxOk 6 ⟨409, 417, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_49 :
    lm212_evBoxOk 6 ⟨417, 425, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_50 :
    lm212_evBoxOk 6 ⟨425, 433, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_51 :
    lm212_evBoxOk 6 ⟨433, 441, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_52 :
    lm212_evBoxOk 6 ⟨441, 449, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_53 :
    lm212_evBoxOk 6 ⟨449, 457, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_54 :
    lm212_evBoxOk 6 ⟨457, 465, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_55 :
    lm212_evBoxOk 6 ⟨465, 473, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_56 :
    lm212_evBoxOk 6 ⟨473, 489, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_57 :
    lm212_evBoxOk 6 ⟨489, 505, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_58 :
    lm212_evBoxOk 6 ⟨505, 521, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_59 :
    lm212_evBoxOk 6 ⟨521, 537, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_60 :
    lm212_evBoxOk 6 ⟨537, 553, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_61 :
    lm212_evBoxOk 6 ⟨553, 569, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_62 :
    lm212_evBoxOk 6 ⟨569, 585, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_63 :
    lm212_evBoxOk 6 ⟨585, 601, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_64 :
    lm212_evBoxOk 6 ⟨601, 617, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_65 :
    lm212_evBoxOk 6 ⟨617, 633, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_66 :
    lm212_evBoxOk 6 ⟨633, 649, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_67 :
    lm212_evBoxOk 6 ⟨649, 665, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_68 :
    lm212_evBoxOk 6 ⟨665, 681, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_69 :
    lm212_evBoxOk 6 ⟨681, 697, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_70 :
    lm212_evBoxOk 6 ⟨697, 713, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_71 :
    lm212_evBoxOk 6 ⟨713, 729, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_72 :
    lm212_evBoxOk 6 ⟨729, 745, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_73 :
    lm212_evBoxOk 6 ⟨745, 777, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_74 :
    lm212_evBoxOk 6 ⟨777, 809, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_75 :
    lm212_evBoxOk 6 ⟨809, 841, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_76 :
    lm212_evBoxOk 6 ⟨841, 873, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_77 :
    lm212_evBoxOk 6 ⟨873, 905, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_78 :
    lm212_evBoxOk 6 ⟨905, 937, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_79 :
    lm212_evBoxOk 6 ⟨937, 969, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_80 :
    lm212_evBoxOk 6 ⟨969, 1001, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_81 :
    lm212_evBoxOk 6 ⟨1001, 1033, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_82 :
    lm212_evBoxOk 6 ⟨1033, 1065, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_83 :
    lm212_evBoxOk 6 ⟨1065, 1097, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_84 :
    lm212_evBoxOk 6 ⟨1097, 1129, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_85 :
    lm212_evBoxOk 6 ⟨1129, 1161, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_86 :
    lm212_evBoxOk 6 ⟨1161, 1193, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_87 :
    lm212_evBoxOk 6 ⟨1193, 1225, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev6_88 :
    lm212_evBoxOk 6 ⟨1225, 1280, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_m11 lm212_m12 lm212_m22
      lm212_m11Col lm212_m12Col lm212_m22Col
      lm212_hsI lm212_hσI lm212_heI
      6 40 1
      537 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_m11 lm212_m12 lm212_m22
      lm212_m11Col lm212_m12Col lm212_m22Col
      lm212_hsI lm212_hσI lm212_heI
      6 40 1
      7 1 (lm212_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_59 <|
  hr
private theorem lm212_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_m11 lm212_m12 lm212_m22
      lm212_m11Col lm212_m12Col lm212_m22Col
      lm212_hsI lm212_hσI lm212_heI
      6 40 1
      537 32 lm212_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev6_88 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm212_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_m11 lm212_m12 lm212_m22
      lm212_m11Col lm212_m12Col lm212_m22Col
      lm212_hsI lm212_hσI lm212_heI
      6 40 1
      7 1 lm212_ev6_boxes = true :=
  lm212_ev6_ok_s0 <|
  lm212_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
