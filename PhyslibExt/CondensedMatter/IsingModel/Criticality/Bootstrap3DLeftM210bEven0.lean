/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_ev0_0 :
    lm210b_evBoxOk 0 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_1 :
    lm210b_evBoxOk 0 ⟨49, 50, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_2 :
    lm210b_evBoxOk 0 ⟨50, 51, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_3 :
    lm210b_evBoxOk 0 ⟨51, 52, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_4 :
    lm210b_evBoxOk 0 ⟨104, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_5 :
    lm210b_evBoxOk 0 ⟨105, 106, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_6 :
    lm210b_evBoxOk 0 ⟨106, 107, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_7 :
    lm210b_evBoxOk 0 ⟨107, 108, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_8 :
    lm210b_evBoxOk 0 ⟨108, 109, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_9 :
    lm210b_evBoxOk 0 ⟨109, 110, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_10 :
    lm210b_evBoxOk 0 ⟨110, 111, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_11 :
    lm210b_evBoxOk 0 ⟨111, 113, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_12 :
    lm210b_evBoxOk 0 ⟨113, 115, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_13 :
    lm210b_evBoxOk 0 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_14 :
    lm210b_evBoxOk 0 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_15 :
    lm210b_evBoxOk 0 ⟨119, 121, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_16 :
    lm210b_evBoxOk 0 ⟨121, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_17 :
    lm210b_evBoxOk 0 ⟨125, 129, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_18 :
    lm210b_evBoxOk 0 ⟨129, 133, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_19 :
    lm210b_evBoxOk 0 ⟨133, 137, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_20 :
    lm210b_evBoxOk 0 ⟨137, 141, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_21 :
    lm210b_evBoxOk 0 ⟨141, 145, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_22 :
    lm210b_evBoxOk 0 ⟨145, 149, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_23 :
    lm210b_evBoxOk 0 ⟨149, 153, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_24 :
    lm210b_evBoxOk 0 ⟨153, 157, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_25 :
    lm210b_evBoxOk 0 ⟨157, 161, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_26 :
    lm210b_evBoxOk 0 ⟨161, 165, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_27 :
    lm210b_evBoxOk 0 ⟨165, 169, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_28 :
    lm210b_evBoxOk 0 ⟨169, 173, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_29 :
    lm210b_evBoxOk 0 ⟨173, 177, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_30 :
    lm210b_evBoxOk 0 ⟨177, 181, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_31 :
    lm210b_evBoxOk 0 ⟨181, 185, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_32 :
    lm210b_evBoxOk 0 ⟨185, 189, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_33 :
    lm210b_evBoxOk 0 ⟨189, 193, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_34 :
    lm210b_evBoxOk 0 ⟨193, 197, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_35 :
    lm210b_evBoxOk 0 ⟨197, 201, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_36 :
    lm210b_evBoxOk 0 ⟨201, 205, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_37 :
    lm210b_evBoxOk 0 ⟨205, 209, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_38 :
    lm210b_evBoxOk 0 ⟨209, 213, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_39 :
    lm210b_evBoxOk 0 ⟨213, 217, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_40 :
    lm210b_evBoxOk 0 ⟨217, 221, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_41 :
    lm210b_evBoxOk 0 ⟨221, 225, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_42 :
    lm210b_evBoxOk 0 ⟨225, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_43 :
    lm210b_evBoxOk 0 ⟨229, 237, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_44 :
    lm210b_evBoxOk 0 ⟨237, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_45 :
    lm210b_evBoxOk 0 ⟨245, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_46 :
    lm210b_evBoxOk 0 ⟨253, 261, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_47 :
    lm210b_evBoxOk 0 ⟨261, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_48 :
    lm210b_evBoxOk 0 ⟨269, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_49 :
    lm210b_evBoxOk 0 ⟨277, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_50 :
    lm210b_evBoxOk 0 ⟨285, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_51 :
    lm210b_evBoxOk 0 ⟨293, 301, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_52 :
    lm210b_evBoxOk 0 ⟨301, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_53 :
    lm210b_evBoxOk 0 ⟨309, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_54 :
    lm210b_evBoxOk 0 ⟨317, 325, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_55 :
    lm210b_evBoxOk 0 ⟨325, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_56 :
    lm210b_evBoxOk 0 ⟨333, 341, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_57 :
    lm210b_evBoxOk 0 ⟨341, 349, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_58 :
    lm210b_evBoxOk 0 ⟨349, 357, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_59 :
    lm210b_evBoxOk 0 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_60 :
    lm210b_evBoxOk 0 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_61 :
    lm210b_evBoxOk 0 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_62 :
    lm210b_evBoxOk 0 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_63 :
    lm210b_evBoxOk 0 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_64 :
    lm210b_evBoxOk 0 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_65 :
    lm210b_evBoxOk 0 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_66 :
    lm210b_evBoxOk 0 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_67 :
    lm210b_evBoxOk 0 ⟨421, 429, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_68 :
    lm210b_evBoxOk 0 ⟨429, 437, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_69 :
    lm210b_evBoxOk 0 ⟨437, 445, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_70 :
    lm210b_evBoxOk 0 ⟨445, 453, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_71 :
    lm210b_evBoxOk 0 ⟨453, 469, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_72 :
    lm210b_evBoxOk 0 ⟨469, 485, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_73 :
    lm210b_evBoxOk 0 ⟨485, 501, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_74 :
    lm210b_evBoxOk 0 ⟨501, 517, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_75 :
    lm210b_evBoxOk 0 ⟨517, 533, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_76 :
    lm210b_evBoxOk 0 ⟨533, 549, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_77 :
    lm210b_evBoxOk 0 ⟨549, 565, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_78 :
    lm210b_evBoxOk 0 ⟨565, 581, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_79 :
    lm210b_evBoxOk 0 ⟨581, 597, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_80 :
    lm210b_evBoxOk 0 ⟨597, 613, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_81 :
    lm210b_evBoxOk 0 ⟨613, 629, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_82 :
    lm210b_evBoxOk 0 ⟨629, 645, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_83 :
    lm210b_evBoxOk 0 ⟨645, 661, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_84 :
    lm210b_evBoxOk 0 ⟨661, 677, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_85 :
    lm210b_evBoxOk 0 ⟨677, 693, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_86 :
    lm210b_evBoxOk 0 ⟨693, 709, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_87 :
    lm210b_evBoxOk 0 ⟨709, 725, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_88 :
    lm210b_evBoxOk 0 ⟨725, 741, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_89 :
    lm210b_evBoxOk 0 ⟨741, 773, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_90 :
    lm210b_evBoxOk 0 ⟨773, 805, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_91 :
    lm210b_evBoxOk 0 ⟨805, 837, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_92 :
    lm210b_evBoxOk 0 ⟨837, 869, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_93 :
    lm210b_evBoxOk 0 ⟨869, 901, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_94 :
    lm210b_evBoxOk 0 ⟨901, 933, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_95 :
    lm210b_evBoxOk 0 ⟨933, 965, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_96 :
    lm210b_evBoxOk 0 ⟨965, 997, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_97 :
    lm210b_evBoxOk 0 ⟨997, 1029, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_98 :
    lm210b_evBoxOk 0 ⟨1029, 1061, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_99 :
    lm210b_evBoxOk 0 ⟨1061, 1093, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_100 :
    lm210b_evBoxOk 0 ⟨1093, 1125, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_101 :
    lm210b_evBoxOk 0 ⟨1125, 1157, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_102 :
    lm210b_evBoxOk 0 ⟨1157, 1189, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_103 :
    lm210b_evBoxOk 0 ⟨1189, 1221, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_104 :
    lm210b_evBoxOk 0 ⟨1221, 1280, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev0_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      0 40 1
      365 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      0 40 1
      3 1 (lm210b_ev0_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_59 <|
  hr
private theorem lm210b_ev0_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      0 40 1
      365 32 lm210b_ev0_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev0_104 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210b_ev0_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      0 40 1
      3 1 lm210b_ev0_boxes = true :=
  lm210b_ev0_ok_s0 <|
  lm210b_ev0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
