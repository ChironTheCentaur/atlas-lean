/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_ev6_0 :
    lm217ba_evBoxOk 6 ⟨224, 225, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_1 :
    lm217ba_evBoxOk 6 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_2 :
    lm217ba_evBoxOk 6 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_3 :
    lm217ba_evBoxOk 6 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_4 :
    lm217ba_evBoxOk 6 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_5 :
    lm217ba_evBoxOk 6 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_6 :
    lm217ba_evBoxOk 6 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_7 :
    lm217ba_evBoxOk 6 ⟨231, 232, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_8 :
    lm217ba_evBoxOk 6 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_9 :
    lm217ba_evBoxOk 6 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_10 :
    lm217ba_evBoxOk 6 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_11 :
    lm217ba_evBoxOk 6 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_12 :
    lm217ba_evBoxOk 6 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_13 :
    lm217ba_evBoxOk 6 ⟨237, 238, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_14 :
    lm217ba_evBoxOk 6 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_15 :
    lm217ba_evBoxOk 6 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_16 :
    lm217ba_evBoxOk 6 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_17 :
    lm217ba_evBoxOk 6 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_18 :
    lm217ba_evBoxOk 6 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_19 :
    lm217ba_evBoxOk 6 ⟨243, 244, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_20 :
    lm217ba_evBoxOk 6 ⟨244, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_21 :
    lm217ba_evBoxOk 6 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_22 :
    lm217ba_evBoxOk 6 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_23 :
    lm217ba_evBoxOk 6 ⟨247, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_24 :
    lm217ba_evBoxOk 6 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_25 :
    lm217ba_evBoxOk 6 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_26 :
    lm217ba_evBoxOk 6 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_27 :
    lm217ba_evBoxOk 6 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_28 :
    lm217ba_evBoxOk 6 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_29 :
    lm217ba_evBoxOk 6 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_30 :
    lm217ba_evBoxOk 6 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_31 :
    lm217ba_evBoxOk 6 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_32 :
    lm217ba_evBoxOk 6 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_33 :
    lm217ba_evBoxOk 6 ⟨267, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_34 :
    lm217ba_evBoxOk 6 ⟨269, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_35 :
    lm217ba_evBoxOk 6 ⟨271, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_36 :
    lm217ba_evBoxOk 6 ⟨273, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_37 :
    lm217ba_evBoxOk 6 ⟨275, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_38 :
    lm217ba_evBoxOk 6 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_39 :
    lm217ba_evBoxOk 6 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_40 :
    lm217ba_evBoxOk 6 ⟨287, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_41 :
    lm217ba_evBoxOk 6 ⟨291, 295, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_42 :
    lm217ba_evBoxOk 6 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_43 :
    lm217ba_evBoxOk 6 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_44 :
    lm217ba_evBoxOk 6 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_45 :
    lm217ba_evBoxOk 6 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_46 :
    lm217ba_evBoxOk 6 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_47 :
    lm217ba_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_48 :
    lm217ba_evBoxOk 6 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_49 :
    lm217ba_evBoxOk 6 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_50 :
    lm217ba_evBoxOk 6 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_51 :
    lm217ba_evBoxOk 6 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_52 :
    lm217ba_evBoxOk 6 ⟨335, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_53 :
    lm217ba_evBoxOk 6 ⟨339, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_54 :
    lm217ba_evBoxOk 6 ⟨343, 351, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_55 :
    lm217ba_evBoxOk 6 ⟨351, 359, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_56 :
    lm217ba_evBoxOk 6 ⟨359, 367, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_57 :
    lm217ba_evBoxOk 6 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_58 :
    lm217ba_evBoxOk 6 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_59 :
    lm217ba_evBoxOk 6 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_60 :
    lm217ba_evBoxOk 6 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_61 :
    lm217ba_evBoxOk 6 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_62 :
    lm217ba_evBoxOk 6 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_63 :
    lm217ba_evBoxOk 6 ⟨415, 423, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_64 :
    lm217ba_evBoxOk 6 ⟨423, 431, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_65 :
    lm217ba_evBoxOk 6 ⟨431, 439, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_66 :
    lm217ba_evBoxOk 6 ⟨439, 447, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_67 :
    lm217ba_evBoxOk 6 ⟨447, 455, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_68 :
    lm217ba_evBoxOk 6 ⟨455, 463, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_69 :
    lm217ba_evBoxOk 6 ⟨463, 471, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_70 :
    lm217ba_evBoxOk 6 ⟨471, 479, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_71 :
    lm217ba_evBoxOk 6 ⟨479, 495, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_72 :
    lm217ba_evBoxOk 6 ⟨495, 511, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_73 :
    lm217ba_evBoxOk 6 ⟨511, 527, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_74 :
    lm217ba_evBoxOk 6 ⟨527, 543, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_75 :
    lm217ba_evBoxOk 6 ⟨543, 559, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_76 :
    lm217ba_evBoxOk 6 ⟨559, 575, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_77 :
    lm217ba_evBoxOk 6 ⟨575, 591, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_78 :
    lm217ba_evBoxOk 6 ⟨591, 607, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_79 :
    lm217ba_evBoxOk 6 ⟨607, 623, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_80 :
    lm217ba_evBoxOk 6 ⟨623, 639, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_81 :
    lm217ba_evBoxOk 6 ⟨639, 655, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_82 :
    lm217ba_evBoxOk 6 ⟨655, 671, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_83 :
    lm217ba_evBoxOk 6 ⟨671, 687, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_84 :
    lm217ba_evBoxOk 6 ⟨687, 703, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_85 :
    lm217ba_evBoxOk 6 ⟨703, 719, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_86 :
    lm217ba_evBoxOk 6 ⟨719, 735, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_87 :
    lm217ba_evBoxOk 6 ⟨735, 751, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_88 :
    lm217ba_evBoxOk 6 ⟨751, 783, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_89 :
    lm217ba_evBoxOk 6 ⟨783, 815, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_90 :
    lm217ba_evBoxOk 6 ⟨815, 847, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_91 :
    lm217ba_evBoxOk 6 ⟨847, 879, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_92 :
    lm217ba_evBoxOk 6 ⟨879, 911, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_93 :
    lm217ba_evBoxOk 6 ⟨911, 943, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_94 :
    lm217ba_evBoxOk 6 ⟨943, 975, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_95 :
    lm217ba_evBoxOk 6 ⟨975, 1007, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_96 :
    lm217ba_evBoxOk 6 ⟨1007, 1039, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_97 :
    lm217ba_evBoxOk 6 ⟨1039, 1071, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_98 :
    lm217ba_evBoxOk 6 ⟨1071, 1103, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_99 :
    lm217ba_evBoxOk 6 ⟨1103, 1135, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_100 :
    lm217ba_evBoxOk 6 ⟨1135, 1167, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_101 :
    lm217ba_evBoxOk 6 ⟨1167, 1199, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_102 :
    lm217ba_evBoxOk 6 ⟨1199, 1231, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_103 :
    lm217ba_evBoxOk 6 ⟨1231, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      6 40 1
      391 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      6 40 1
      7 1 (lm217ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_59 <|
  hr
private theorem lm217ba_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      6 40 1
      391 32 lm217ba_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev6_103 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm217ba_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      6 40 1
      7 1 lm217ba_ev6_boxes = true :=
  lm217ba_ev6_ok_s0 <|
  lm217ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
