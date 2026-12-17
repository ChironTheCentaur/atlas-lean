/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_ev6_0 :
    lm210a_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_1 :
    lm210a_evBoxOk 6 ⟨225, 227, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_2 :
    lm210a_evBoxOk 6 ⟨227, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_3 :
    lm210a_evBoxOk 6 ⟨229, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_4 :
    lm210a_evBoxOk 6 ⟨231, 233, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_5 :
    lm210a_evBoxOk 6 ⟨233, 237, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_6 :
    lm210a_evBoxOk 6 ⟨237, 239, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_7 :
    lm210a_evBoxOk 6 ⟨239, 241, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_8 :
    lm210a_evBoxOk 6 ⟨241, 243, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_9 :
    lm210a_evBoxOk 6 ⟨243, 245, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_10 :
    lm210a_evBoxOk 6 ⟨245, 247, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_11 :
    lm210a_evBoxOk 6 ⟨247, 249, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_12 :
    lm210a_evBoxOk 6 ⟨249, 251, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_13 :
    lm210a_evBoxOk 6 ⟨251, 253, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_14 :
    lm210a_evBoxOk 6 ⟨253, 255, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_15 :
    lm210a_evBoxOk 6 ⟨255, 257, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_16 :
    lm210a_evBoxOk 6 ⟨257, 261, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_17 :
    lm210a_evBoxOk 6 ⟨261, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_18 :
    lm210a_evBoxOk 6 ⟨265, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_19 :
    lm210a_evBoxOk 6 ⟨269, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_20 :
    lm210a_evBoxOk 6 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_21 :
    lm210a_evBoxOk 6 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_22 :
    lm210a_evBoxOk 6 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_23 :
    lm210a_evBoxOk 6 ⟨285, 289, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_24 :
    lm210a_evBoxOk 6 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_25 :
    lm210a_evBoxOk 6 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_26 :
    lm210a_evBoxOk 6 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_27 :
    lm210a_evBoxOk 6 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_28 :
    lm210a_evBoxOk 6 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_29 :
    lm210a_evBoxOk 6 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_30 :
    lm210a_evBoxOk 6 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_31 :
    lm210a_evBoxOk 6 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_32 :
    lm210a_evBoxOk 6 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_33 :
    lm210a_evBoxOk 6 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_34 :
    lm210a_evBoxOk 6 ⟨329, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_35 :
    lm210a_evBoxOk 6 ⟨333, 341, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_36 :
    lm210a_evBoxOk 6 ⟨341, 349, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_37 :
    lm210a_evBoxOk 6 ⟨349, 357, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_38 :
    lm210a_evBoxOk 6 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_39 :
    lm210a_evBoxOk 6 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_40 :
    lm210a_evBoxOk 6 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_41 :
    lm210a_evBoxOk 6 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_42 :
    lm210a_evBoxOk 6 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_43 :
    lm210a_evBoxOk 6 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_44 :
    lm210a_evBoxOk 6 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_45 :
    lm210a_evBoxOk 6 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_46 :
    lm210a_evBoxOk 6 ⟨421, 429, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_47 :
    lm210a_evBoxOk 6 ⟨429, 437, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_48 :
    lm210a_evBoxOk 6 ⟨437, 445, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_49 :
    lm210a_evBoxOk 6 ⟨445, 453, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_50 :
    lm210a_evBoxOk 6 ⟨453, 461, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_51 :
    lm210a_evBoxOk 6 ⟨461, 469, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_52 :
    lm210a_evBoxOk 6 ⟨469, 485, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_53 :
    lm210a_evBoxOk 6 ⟨485, 501, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_54 :
    lm210a_evBoxOk 6 ⟨501, 517, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_55 :
    lm210a_evBoxOk 6 ⟨517, 533, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_56 :
    lm210a_evBoxOk 6 ⟨533, 549, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_57 :
    lm210a_evBoxOk 6 ⟨549, 565, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_58 :
    lm210a_evBoxOk 6 ⟨565, 581, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_59 :
    lm210a_evBoxOk 6 ⟨581, 597, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_60 :
    lm210a_evBoxOk 6 ⟨597, 613, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_61 :
    lm210a_evBoxOk 6 ⟨613, 629, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_62 :
    lm210a_evBoxOk 6 ⟨629, 645, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_63 :
    lm210a_evBoxOk 6 ⟨645, 661, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_64 :
    lm210a_evBoxOk 6 ⟨661, 677, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_65 :
    lm210a_evBoxOk 6 ⟨677, 693, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_66 :
    lm210a_evBoxOk 6 ⟨693, 709, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_67 :
    lm210a_evBoxOk 6 ⟨709, 725, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_68 :
    lm210a_evBoxOk 6 ⟨725, 741, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_69 :
    lm210a_evBoxOk 6 ⟨741, 773, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_70 :
    lm210a_evBoxOk 6 ⟨773, 805, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_71 :
    lm210a_evBoxOk 6 ⟨805, 837, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_72 :
    lm210a_evBoxOk 6 ⟨837, 869, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_73 :
    lm210a_evBoxOk 6 ⟨869, 901, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_74 :
    lm210a_evBoxOk 6 ⟨901, 933, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_75 :
    lm210a_evBoxOk 6 ⟨933, 965, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_76 :
    lm210a_evBoxOk 6 ⟨965, 997, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_77 :
    lm210a_evBoxOk 6 ⟨997, 1029, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_78 :
    lm210a_evBoxOk 6 ⟨1029, 1061, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_79 :
    lm210a_evBoxOk 6 ⟨1061, 1093, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_80 :
    lm210a_evBoxOk 6 ⟨1093, 1125, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_81 :
    lm210a_evBoxOk 6 ⟨1125, 1157, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_82 :
    lm210a_evBoxOk 6 ⟨1157, 1189, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_83 :
    lm210a_evBoxOk 6 ⟨1189, 1221, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_84 :
    lm210a_evBoxOk 6 ⟨1221, 1280, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      6 40 1
      597 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      6 40 1
      7 1 (lm210a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_59 <|
  hr
private theorem lm210a_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      6 40 1
      597 32 lm210a_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev6_84 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210a_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      6 40 1
      7 1 lm210a_ev6_boxes = true :=
  lm210a_ev6_ok_s0 <|
  lm210a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
