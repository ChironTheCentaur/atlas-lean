/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5030, 0.5045] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm203` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm203_ev6_0 :
    lm203_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_1 :
    lm203_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_2 :
    lm203_evBoxOk 6 ⟨227, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_3 :
    lm203_evBoxOk 6 ⟨229, 231, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_4 :
    lm203_evBoxOk 6 ⟨231, 233, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_5 :
    lm203_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_6 :
    lm203_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_7 :
    lm203_evBoxOk 6 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_8 :
    lm203_evBoxOk 6 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_9 :
    lm203_evBoxOk 6 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_10 :
    lm203_evBoxOk 6 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_11 :
    lm203_evBoxOk 6 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_12 :
    lm203_evBoxOk 6 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_13 :
    lm203_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_14 :
    lm203_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_15 :
    lm203_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_16 :
    lm203_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_17 :
    lm203_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_18 :
    lm203_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_19 :
    lm203_evBoxOk 6 ⟨261, 263, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_20 :
    lm203_evBoxOk 6 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_21 :
    lm203_evBoxOk 6 ⟨265, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_22 :
    lm203_evBoxOk 6 ⟨267, 271, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_23 :
    lm203_evBoxOk 6 ⟨271, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_24 :
    lm203_evBoxOk 6 ⟨275, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_25 :
    lm203_evBoxOk 6 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_26 :
    lm203_evBoxOk 6 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_27 :
    lm203_evBoxOk 6 ⟨287, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_28 :
    lm203_evBoxOk 6 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_29 :
    lm203_evBoxOk 6 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_30 :
    lm203_evBoxOk 6 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_31 :
    lm203_evBoxOk 6 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_32 :
    lm203_evBoxOk 6 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_33 :
    lm203_evBoxOk 6 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_34 :
    lm203_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_35 :
    lm203_evBoxOk 6 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_36 :
    lm203_evBoxOk 6 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_37 :
    lm203_evBoxOk 6 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_38 :
    lm203_evBoxOk 6 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_39 :
    lm203_evBoxOk 6 ⟨335, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_40 :
    lm203_evBoxOk 6 ⟨339, 347, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_41 :
    lm203_evBoxOk 6 ⟨347, 355, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_42 :
    lm203_evBoxOk 6 ⟨355, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_43 :
    lm203_evBoxOk 6 ⟨363, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_44 :
    lm203_evBoxOk 6 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_45 :
    lm203_evBoxOk 6 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_46 :
    lm203_evBoxOk 6 ⟨387, 395, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_47 :
    lm203_evBoxOk 6 ⟨395, 403, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_48 :
    lm203_evBoxOk 6 ⟨403, 411, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_49 :
    lm203_evBoxOk 6 ⟨411, 419, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_50 :
    lm203_evBoxOk 6 ⟨419, 427, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_51 :
    lm203_evBoxOk 6 ⟨427, 435, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_52 :
    lm203_evBoxOk 6 ⟨435, 443, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_53 :
    lm203_evBoxOk 6 ⟨443, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_54 :
    lm203_evBoxOk 6 ⟨451, 459, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_55 :
    lm203_evBoxOk 6 ⟨459, 467, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_56 :
    lm203_evBoxOk 6 ⟨467, 475, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_57 :
    lm203_evBoxOk 6 ⟨475, 491, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_58 :
    lm203_evBoxOk 6 ⟨491, 507, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_59 :
    lm203_evBoxOk 6 ⟨507, 523, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_60 :
    lm203_evBoxOk 6 ⟨523, 539, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_61 :
    lm203_evBoxOk 6 ⟨539, 555, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_62 :
    lm203_evBoxOk 6 ⟨555, 571, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_63 :
    lm203_evBoxOk 6 ⟨571, 587, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_64 :
    lm203_evBoxOk 6 ⟨587, 603, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_65 :
    lm203_evBoxOk 6 ⟨603, 619, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_66 :
    lm203_evBoxOk 6 ⟨619, 635, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_67 :
    lm203_evBoxOk 6 ⟨635, 651, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_68 :
    lm203_evBoxOk 6 ⟨651, 667, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_69 :
    lm203_evBoxOk 6 ⟨667, 683, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_70 :
    lm203_evBoxOk 6 ⟨683, 699, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_71 :
    lm203_evBoxOk 6 ⟨699, 715, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_72 :
    lm203_evBoxOk 6 ⟨715, 731, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_73 :
    lm203_evBoxOk 6 ⟨731, 763, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_74 :
    lm203_evBoxOk 6 ⟨763, 795, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_75 :
    lm203_evBoxOk 6 ⟨795, 827, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_76 :
    lm203_evBoxOk 6 ⟨827, 859, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_77 :
    lm203_evBoxOk 6 ⟨859, 891, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_78 :
    lm203_evBoxOk 6 ⟨891, 923, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev6_79 :
    lm203_evBoxOk 6 ⟨923, 955, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_80 :
    lm203_evBoxOk 6 ⟨955, 987, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_81 :
    lm203_evBoxOk 6 ⟨987, 1019, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_82 :
    lm203_evBoxOk 6 ⟨1019, 1051, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_83 :
    lm203_evBoxOk 6 ⟨1051, 1083, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_84 :
    lm203_evBoxOk 6 ⟨1083, 1115, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_85 :
    lm203_evBoxOk 6 ⟨1115, 1147, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_86 :
    lm203_evBoxOk 6 ⟨1147, 1179, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_87 :
    lm203_evBoxOk 6 ⟨1179, 1211, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_88 :
    lm203_evBoxOk 6 ⟨1211, 1243, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_89 :
    lm203_evBoxOk 6 ⟨1243, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      6 40 1
      523 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      6 40 1
      7 1 (lm203_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_59 <|
  hr
private theorem lm203_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      6 40 1
      523 32 lm203_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev6_89 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm203_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      6 40 1
      7 1 lm203_ev6_boxes = true :=
  lm203_ev6_ok_s0 <|
  lm203_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
