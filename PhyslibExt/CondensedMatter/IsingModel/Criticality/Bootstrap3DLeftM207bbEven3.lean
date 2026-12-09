/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_ev6_0 :
    lm207bb_evBoxOk 6 ⟨224, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_1 :
    lm207bb_evBoxOk 6 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_2 :
    lm207bb_evBoxOk 6 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_3 :
    lm207bb_evBoxOk 6 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_4 :
    lm207bb_evBoxOk 6 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_5 :
    lm207bb_evBoxOk 6 ⟨229, 230, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_6 :
    lm207bb_evBoxOk 6 ⟨230, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_7 :
    lm207bb_evBoxOk 6 ⟨231, 232, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_8 :
    lm207bb_evBoxOk 6 ⟨232, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_9 :
    lm207bb_evBoxOk 6 ⟨233, 234, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_10 :
    lm207bb_evBoxOk 6 ⟨234, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_11 :
    lm207bb_evBoxOk 6 ⟨235, 236, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_12 :
    lm207bb_evBoxOk 6 ⟨236, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_13 :
    lm207bb_evBoxOk 6 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_14 :
    lm207bb_evBoxOk 6 ⟨238, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_15 :
    lm207bb_evBoxOk 6 ⟨239, 240, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_16 :
    lm207bb_evBoxOk 6 ⟨240, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_17 :
    lm207bb_evBoxOk 6 ⟨241, 242, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_18 :
    lm207bb_evBoxOk 6 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_19 :
    lm207bb_evBoxOk 6 ⟨243, 244, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_20 :
    lm207bb_evBoxOk 6 ⟨244, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_21 :
    lm207bb_evBoxOk 6 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_22 :
    lm207bb_evBoxOk 6 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_23 :
    lm207bb_evBoxOk 6 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_24 :
    lm207bb_evBoxOk 6 ⟨124, 125, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_25 :
    lm207bb_evBoxOk 6 ⟨125, 126, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_26 :
    lm207bb_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_27 :
    lm207bb_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_28 :
    lm207bb_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_29 :
    lm207bb_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_30 :
    lm207bb_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_31 :
    lm207bb_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_32 :
    lm207bb_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_33 :
    lm207bb_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_34 :
    lm207bb_evBoxOk 6 ⟨134, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_35 :
    lm207bb_evBoxOk 6 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_36 :
    lm207bb_evBoxOk 6 ⟨136, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_37 :
    lm207bb_evBoxOk 6 ⟨137, 139, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_38 :
    lm207bb_evBoxOk 6 ⟨139, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_39 :
    lm207bb_evBoxOk 6 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_40 :
    lm207bb_evBoxOk 6 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_41 :
    lm207bb_evBoxOk 6 ⟨145, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_42 :
    lm207bb_evBoxOk 6 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_43 :
    lm207bb_evBoxOk 6 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_44 :
    lm207bb_evBoxOk 6 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_45 :
    lm207bb_evBoxOk 6 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_46 :
    lm207bb_evBoxOk 6 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_47 :
    lm207bb_evBoxOk 6 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_48 :
    lm207bb_evBoxOk 6 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_49 :
    lm207bb_evBoxOk 6 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_50 :
    lm207bb_evBoxOk 6 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_51 :
    lm207bb_evBoxOk 6 ⟨165, 167, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_52 :
    lm207bb_evBoxOk 6 ⟨167, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_53 :
    lm207bb_evBoxOk 6 ⟨169, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_54 :
    lm207bb_evBoxOk 6 ⟨171, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_55 :
    lm207bb_evBoxOk 6 ⟨173, 177, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_56 :
    lm207bb_evBoxOk 6 ⟨177, 181, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_57 :
    lm207bb_evBoxOk 6 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_58 :
    lm207bb_evBoxOk 6 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_59 :
    lm207bb_evBoxOk 6 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_60 :
    lm207bb_evBoxOk 6 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_61 :
    lm207bb_evBoxOk 6 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_62 :
    lm207bb_evBoxOk 6 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_63 :
    lm207bb_evBoxOk 6 ⟨205, 209, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_64 :
    lm207bb_evBoxOk 6 ⟨209, 213, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_65 :
    lm207bb_evBoxOk 6 ⟨213, 217, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_66 :
    lm207bb_evBoxOk 6 ⟨217, 221, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_67 :
    lm207bb_evBoxOk 6 ⟨221, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_68 :
    lm207bb_evBoxOk 6 ⟨225, 229, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_69 :
    lm207bb_evBoxOk 6 ⟨229, 233, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_70 :
    lm207bb_evBoxOk 6 ⟨233, 237, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_71 :
    lm207bb_evBoxOk 6 ⟨237, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_72 :
    lm207bb_evBoxOk 6 ⟨241, 249, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_73 :
    lm207bb_evBoxOk 6 ⟨249, 257, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_74 :
    lm207bb_evBoxOk 6 ⟨257, 265, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_75 :
    lm207bb_evBoxOk 6 ⟨265, 273, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_76 :
    lm207bb_evBoxOk 6 ⟨273, 281, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_77 :
    lm207bb_evBoxOk 6 ⟨281, 289, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_78 :
    lm207bb_evBoxOk 6 ⟨289, 297, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_79 :
    lm207bb_evBoxOk 6 ⟨297, 305, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_80 :
    lm207bb_evBoxOk 6 ⟨305, 313, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_81 :
    lm207bb_evBoxOk 6 ⟨313, 321, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_82 :
    lm207bb_evBoxOk 6 ⟨321, 329, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_83 :
    lm207bb_evBoxOk 6 ⟨329, 337, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_84 :
    lm207bb_evBoxOk 6 ⟨337, 345, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_85 :
    lm207bb_evBoxOk 6 ⟨345, 353, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_86 :
    lm207bb_evBoxOk 6 ⟨353, 361, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_87 :
    lm207bb_evBoxOk 6 ⟨361, 369, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_88 :
    lm207bb_evBoxOk 6 ⟨369, 385, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_89 :
    lm207bb_evBoxOk 6 ⟨385, 401, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_90 :
    lm207bb_evBoxOk 6 ⟨401, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_91 :
    lm207bb_evBoxOk 6 ⟨417, 433, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_92 :
    lm207bb_evBoxOk 6 ⟨433, 449, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_93 :
    lm207bb_evBoxOk 6 ⟨449, 465, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_94 :
    lm207bb_evBoxOk 6 ⟨465, 481, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_95 :
    lm207bb_evBoxOk 6 ⟨481, 497, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_96 :
    lm207bb_evBoxOk 6 ⟨497, 513, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_97 :
    lm207bb_evBoxOk 6 ⟨513, 529, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_98 :
    lm207bb_evBoxOk 6 ⟨529, 545, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_99 :
    lm207bb_evBoxOk 6 ⟨545, 561, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_100 :
    lm207bb_evBoxOk 6 ⟨561, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_101 :
    lm207bb_evBoxOk 6 ⟨577, 593, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_102 :
    lm207bb_evBoxOk 6 ⟨593, 609, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_103 :
    lm207bb_evBoxOk 6 ⟨1218, 1249, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_104 :
    lm207bb_evBoxOk 6 ⟨1249, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      6 40 1
      193 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      6 40 1
      7 1 (lm207bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_59 <|
  hr
private theorem lm207bb_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      6 40 1
      193 16 lm207bb_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev6_104 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm207bb_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      6 40 1
      7 1 lm207bb_ev6_boxes = true :=
  lm207bb_ev6_ok_s0 <|
  lm207bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
