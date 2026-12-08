/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_ev6_0 :
    lm216b_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_1 :
    lm216b_evBoxOk 6 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_2 :
    lm216b_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_3 :
    lm216b_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_4 :
    lm216b_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_5 :
    lm216b_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_6 :
    lm216b_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_7 :
    lm216b_evBoxOk 6 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_8 :
    lm216b_evBoxOk 6 ⟨239, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_9 :
    lm216b_evBoxOk 6 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_10 :
    lm216b_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_11 :
    lm216b_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_12 :
    lm216b_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_13 :
    lm216b_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_14 :
    lm216b_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_15 :
    lm216b_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_16 :
    lm216b_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_17 :
    lm216b_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_18 :
    lm216b_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_19 :
    lm216b_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_20 :
    lm216b_evBoxOk 6 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_21 :
    lm216b_evBoxOk 6 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_22 :
    lm216b_evBoxOk 6 ⟨267, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_23 :
    lm216b_evBoxOk 6 ⟨269, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_24 :
    lm216b_evBoxOk 6 ⟨271, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_25 :
    lm216b_evBoxOk 6 ⟨273, 277, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_26 :
    lm216b_evBoxOk 6 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_27 :
    lm216b_evBoxOk 6 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_28 :
    lm216b_evBoxOk 6 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_29 :
    lm216b_evBoxOk 6 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_30 :
    lm216b_evBoxOk 6 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_31 :
    lm216b_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_32 :
    lm216b_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_33 :
    lm216b_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_34 :
    lm216b_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_35 :
    lm216b_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_36 :
    lm216b_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_37 :
    lm216b_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_38 :
    lm216b_evBoxOk 6 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_39 :
    lm216b_evBoxOk 6 ⟨329, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_40 :
    lm216b_evBoxOk 6 ⟨333, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_41 :
    lm216b_evBoxOk 6 ⟨337, 341, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_42 :
    lm216b_evBoxOk 6 ⟨341, 345, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_43 :
    lm216b_evBoxOk 6 ⟨345, 353, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_44 :
    lm216b_evBoxOk 6 ⟨353, 361, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_45 :
    lm216b_evBoxOk 6 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_46 :
    lm216b_evBoxOk 6 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_47 :
    lm216b_evBoxOk 6 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_48 :
    lm216b_evBoxOk 6 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_49 :
    lm216b_evBoxOk 6 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_50 :
    lm216b_evBoxOk 6 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_51 :
    lm216b_evBoxOk 6 ⟨409, 417, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_52 :
    lm216b_evBoxOk 6 ⟨417, 425, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_53 :
    lm216b_evBoxOk 6 ⟨425, 433, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_54 :
    lm216b_evBoxOk 6 ⟨433, 441, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_55 :
    lm216b_evBoxOk 6 ⟨441, 449, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_56 :
    lm216b_evBoxOk 6 ⟨449, 457, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_57 :
    lm216b_evBoxOk 6 ⟨457, 465, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_58 :
    lm216b_evBoxOk 6 ⟨465, 473, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_59 :
    lm216b_evBoxOk 6 ⟨473, 481, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_60 :
    lm216b_evBoxOk 6 ⟨481, 497, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_61 :
    lm216b_evBoxOk 6 ⟨497, 513, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_62 :
    lm216b_evBoxOk 6 ⟨513, 529, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_63 :
    lm216b_evBoxOk 6 ⟨529, 545, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_64 :
    lm216b_evBoxOk 6 ⟨545, 561, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_65 :
    lm216b_evBoxOk 6 ⟨561, 577, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_66 :
    lm216b_evBoxOk 6 ⟨577, 593, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_67 :
    lm216b_evBoxOk 6 ⟨593, 609, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_68 :
    lm216b_evBoxOk 6 ⟨609, 625, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_69 :
    lm216b_evBoxOk 6 ⟨625, 641, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_70 :
    lm216b_evBoxOk 6 ⟨641, 657, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_71 :
    lm216b_evBoxOk 6 ⟨657, 673, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_72 :
    lm216b_evBoxOk 6 ⟨673, 689, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_73 :
    lm216b_evBoxOk 6 ⟨689, 705, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_74 :
    lm216b_evBoxOk 6 ⟨705, 721, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_75 :
    lm216b_evBoxOk 6 ⟨721, 737, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_76 :
    lm216b_evBoxOk 6 ⟨737, 769, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_77 :
    lm216b_evBoxOk 6 ⟨769, 801, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_78 :
    lm216b_evBoxOk 6 ⟨801, 833, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_79 :
    lm216b_evBoxOk 6 ⟨833, 865, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_80 :
    lm216b_evBoxOk 6 ⟨865, 897, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_81 :
    lm216b_evBoxOk 6 ⟨897, 929, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_82 :
    lm216b_evBoxOk 6 ⟨929, 961, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_83 :
    lm216b_evBoxOk 6 ⟨961, 993, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_84 :
    lm216b_evBoxOk 6 ⟨993, 1025, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_85 :
    lm216b_evBoxOk 6 ⟨1025, 1057, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_86 :
    lm216b_evBoxOk 6 ⟨1057, 1089, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_87 :
    lm216b_evBoxOk 6 ⟨1089, 1121, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_88 :
    lm216b_evBoxOk 6 ⟨1121, 1153, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_89 :
    lm216b_evBoxOk 6 ⟨1153, 1185, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_90 :
    lm216b_evBoxOk 6 ⟨1185, 1217, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_91 :
    lm216b_evBoxOk 6 ⟨2434, 2497, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_92 :
    lm216b_evBoxOk 6 ⟨2497, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      6 40 1
      481 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      6 40 1
      7 1 (lm216b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_59 <|
  hr
private theorem lm216b_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      6 40 1
      481 32 lm216b_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev6_92 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm216b_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      6 40 1
      7 1 lm216b_ev6_boxes = true :=
  lm216b_ev6_ok_s0 <|
  lm216b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
