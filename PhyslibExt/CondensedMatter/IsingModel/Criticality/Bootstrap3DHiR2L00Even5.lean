/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 5 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev10_0 :
    hr2l_00_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_1 :
    hr2l_00_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_2 :
    hr2l_00_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_3 :
    hr2l_00_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_4 :
    hr2l_00_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_5 :
    hr2l_00_evBoxOk 10 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_6 :
    hr2l_00_evBoxOk 10 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_7 :
    hr2l_00_evBoxOk 10 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_8 :
    hr2l_00_evBoxOk 10 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_9 :
    hr2l_00_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_10 :
    hr2l_00_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_11 :
    hr2l_00_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_12 :
    hr2l_00_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_13 :
    hr2l_00_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_14 :
    hr2l_00_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_15 :
    hr2l_00_evBoxOk 10 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_16 :
    hr2l_00_evBoxOk 10 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_17 :
    hr2l_00_evBoxOk 10 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_18 :
    hr2l_00_evBoxOk 10 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_19 :
    hr2l_00_evBoxOk 10 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_20 :
    hr2l_00_evBoxOk 10 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_21 :
    hr2l_00_evBoxOk 10 ⟨197, 199, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_22 :
    hr2l_00_evBoxOk 10 ⟨199, 201, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_23 :
    hr2l_00_evBoxOk 10 ⟨201, 203, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_24 :
    hr2l_00_evBoxOk 10 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_25 :
    hr2l_00_evBoxOk 10 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_26 :
    hr2l_00_evBoxOk 10 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_27 :
    hr2l_00_evBoxOk 10 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_28 :
    hr2l_00_evBoxOk 10 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_29 :
    hr2l_00_evBoxOk 10 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_30 :
    hr2l_00_evBoxOk 10 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_31 :
    hr2l_00_evBoxOk 10 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_32 :
    hr2l_00_evBoxOk 10 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_33 :
    hr2l_00_evBoxOk 10 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_34 :
    hr2l_00_evBoxOk 10 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_35 :
    hr2l_00_evBoxOk 10 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_36 :
    hr2l_00_evBoxOk 10 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_37 :
    hr2l_00_evBoxOk 10 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_38 :
    hr2l_00_evBoxOk 10 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_39 :
    hr2l_00_evBoxOk 10 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_40 :
    hr2l_00_evBoxOk 10 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_41 :
    hr2l_00_evBoxOk 10 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_42 :
    hr2l_00_evBoxOk 10 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_43 :
    hr2l_00_evBoxOk 10 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_44 :
    hr2l_00_evBoxOk 10 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_45 :
    hr2l_00_evBoxOk 10 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_46 :
    hr2l_00_evBoxOk 10 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_47 :
    hr2l_00_evBoxOk 10 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_48 :
    hr2l_00_evBoxOk 10 ⟨251, 255, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_49 :
    hr2l_00_evBoxOk 10 ⟨255, 259, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_50 :
    hr2l_00_evBoxOk 10 ⟨259, 263, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_51 :
    hr2l_00_evBoxOk 10 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_52 :
    hr2l_00_evBoxOk 10 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_53 :
    hr2l_00_evBoxOk 10 ⟨271, 275, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_54 :
    hr2l_00_evBoxOk 10 ⟨275, 279, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_55 :
    hr2l_00_evBoxOk 10 ⟨279, 283, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_56 :
    hr2l_00_evBoxOk 10 ⟨283, 287, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_57 :
    hr2l_00_evBoxOk 10 ⟨287, 291, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_58 :
    hr2l_00_evBoxOk 10 ⟨291, 295, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_59 :
    hr2l_00_evBoxOk 10 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_60 :
    hr2l_00_evBoxOk 10 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_61 :
    hr2l_00_evBoxOk 10 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_62 :
    hr2l_00_evBoxOk 10 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_63 :
    hr2l_00_evBoxOk 10 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_64 :
    hr2l_00_evBoxOk 10 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_65 :
    hr2l_00_evBoxOk 10 ⟨319, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_66 :
    hr2l_00_evBoxOk 10 ⟨323, 327, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_67 :
    hr2l_00_evBoxOk 10 ⟨327, 331, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_68 :
    hr2l_00_evBoxOk 10 ⟨331, 335, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_69 :
    hr2l_00_evBoxOk 10 ⟨335, 339, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_70 :
    hr2l_00_evBoxOk 10 ⟨339, 343, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_71 :
    hr2l_00_evBoxOk 10 ⟨343, 347, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_72 :
    hr2l_00_evBoxOk 10 ⟨347, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_73 :
    hr2l_00_evBoxOk 10 ⟨351, 359, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_74 :
    hr2l_00_evBoxOk 10 ⟨359, 367, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_75 :
    hr2l_00_evBoxOk 10 ⟨367, 375, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_76 :
    hr2l_00_evBoxOk 10 ⟨375, 383, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_77 :
    hr2l_00_evBoxOk 10 ⟨383, 391, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_78 :
    hr2l_00_evBoxOk 10 ⟨391, 399, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_79 :
    hr2l_00_evBoxOk 10 ⟨399, 407, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_80 :
    hr2l_00_evBoxOk 10 ⟨407, 415, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_81 :
    hr2l_00_evBoxOk 10 ⟨415, 423, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_82 :
    hr2l_00_evBoxOk 10 ⟨423, 431, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_83 :
    hr2l_00_evBoxOk 10 ⟨431, 439, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_84 :
    hr2l_00_evBoxOk 10 ⟨439, 447, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_85 :
    hr2l_00_evBoxOk 10 ⟨447, 455, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_86 :
    hr2l_00_evBoxOk 10 ⟨455, 463, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_87 :
    hr2l_00_evBoxOk 10 ⟨463, 471, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_88 :
    hr2l_00_evBoxOk 10 ⟨471, 479, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_89 :
    hr2l_00_evBoxOk 10 ⟨479, 495, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_90 :
    hr2l_00_evBoxOk 10 ⟨495, 511, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_91 :
    hr2l_00_evBoxOk 10 ⟨511, 527, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_92 :
    hr2l_00_evBoxOk 10 ⟨527, 543, 16, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_93 :
    hr2l_00_evBoxOk 10 ⟨543, 559, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_94 :
    hr2l_00_evBoxOk 10 ⟨559, 575, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_95 :
    hr2l_00_evBoxOk 10 ⟨575, 591, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_96 :
    hr2l_00_evBoxOk 10 ⟨591, 607, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_97 :
    hr2l_00_evBoxOk 10 ⟨607, 623, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_98 :
    hr2l_00_evBoxOk 10 ⟨623, 639, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_99 :
    hr2l_00_evBoxOk 10 ⟨639, 655, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_100 :
    hr2l_00_evBoxOk 10 ⟨655, 671, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_101 :
    hr2l_00_evBoxOk 10 ⟨671, 687, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_102 :
    hr2l_00_evBoxOk 10 ⟨687, 703, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_103 :
    hr2l_00_evBoxOk 10 ⟨703, 719, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_104 :
    hr2l_00_evBoxOk 10 ⟨719, 735, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_105 :
    hr2l_00_evBoxOk 10 ⟨735, 751, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_106 :
    hr2l_00_evBoxOk 10 ⟨751, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      10 48 1
      299 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      10 48 1
      11 1 (hr2l_00_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_59 <|
  hr
private theorem hr2l_00_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      10 48 1
      299 16 hr2l_00_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev10_106 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem hr2l_00_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      10 48 1
      11 1 hr2l_00_ev10_boxes = true :=
  hr2l_00_ev10_ok_s0 <|
  hr2l_00_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
