/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05baCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.501875, 0.5030] x [1.14475, 1.147375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm1Cap05ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05ba_ev6_0 :
    lm1Cap05ba_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_1 :
    lm1Cap05ba_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_2 :
    lm1Cap05ba_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_3 :
    lm1Cap05ba_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_4 :
    lm1Cap05ba_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_5 :
    lm1Cap05ba_evBoxOk 6 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_6 :
    lm1Cap05ba_evBoxOk 6 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_7 :
    lm1Cap05ba_evBoxOk 6 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_8 :
    lm1Cap05ba_evBoxOk 6 ⟨239, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_9 :
    lm1Cap05ba_evBoxOk 6 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_10 :
    lm1Cap05ba_evBoxOk 6 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_11 :
    lm1Cap05ba_evBoxOk 6 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_12 :
    lm1Cap05ba_evBoxOk 6 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_13 :
    lm1Cap05ba_evBoxOk 6 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_14 :
    lm1Cap05ba_evBoxOk 6 ⟨248, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_15 :
    lm1Cap05ba_evBoxOk 6 ⟨249, 250, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_16 :
    lm1Cap05ba_evBoxOk 6 ⟨250, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_17 :
    lm1Cap05ba_evBoxOk 6 ⟨251, 252, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_18 :
    lm1Cap05ba_evBoxOk 6 ⟨252, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_19 :
    lm1Cap05ba_evBoxOk 6 ⟨253, 254, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_20 :
    lm1Cap05ba_evBoxOk 6 ⟨254, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_21 :
    lm1Cap05ba_evBoxOk 6 ⟨255, 256, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_22 :
    lm1Cap05ba_evBoxOk 6 ⟨256, 257, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_23 :
    lm1Cap05ba_evBoxOk 6 ⟨257, 258, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_24 :
    lm1Cap05ba_evBoxOk 6 ⟨258, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_25 :
    lm1Cap05ba_evBoxOk 6 ⟨259, 260, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_26 :
    lm1Cap05ba_evBoxOk 6 ⟨260, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_27 :
    lm1Cap05ba_evBoxOk 6 ⟨261, 263, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_28 :
    lm1Cap05ba_evBoxOk 6 ⟨263, 265, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_29 :
    lm1Cap05ba_evBoxOk 6 ⟨265, 267, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_30 :
    lm1Cap05ba_evBoxOk 6 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_31 :
    lm1Cap05ba_evBoxOk 6 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_32 :
    lm1Cap05ba_evBoxOk 6 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_33 :
    lm1Cap05ba_evBoxOk 6 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_34 :
    lm1Cap05ba_evBoxOk 6 ⟨275, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_35 :
    lm1Cap05ba_evBoxOk 6 ⟨277, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_36 :
    lm1Cap05ba_evBoxOk 6 ⟨279, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_37 :
    lm1Cap05ba_evBoxOk 6 ⟨281, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_38 :
    lm1Cap05ba_evBoxOk 6 ⟨283, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_39 :
    lm1Cap05ba_evBoxOk 6 ⟨285, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_40 :
    lm1Cap05ba_evBoxOk 6 ⟨287, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_41 :
    lm1Cap05ba_evBoxOk 6 ⟨289, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_42 :
    lm1Cap05ba_evBoxOk 6 ⟨291, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_43 :
    lm1Cap05ba_evBoxOk 6 ⟨293, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_44 :
    lm1Cap05ba_evBoxOk 6 ⟨295, 299, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_45 :
    lm1Cap05ba_evBoxOk 6 ⟨299, 303, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_46 :
    lm1Cap05ba_evBoxOk 6 ⟨303, 307, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_47 :
    lm1Cap05ba_evBoxOk 6 ⟨307, 311, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_48 :
    lm1Cap05ba_evBoxOk 6 ⟨311, 315, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_49 :
    lm1Cap05ba_evBoxOk 6 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_50 :
    lm1Cap05ba_evBoxOk 6 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_51 :
    lm1Cap05ba_evBoxOk 6 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_52 :
    lm1Cap05ba_evBoxOk 6 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_53 :
    lm1Cap05ba_evBoxOk 6 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_54 :
    lm1Cap05ba_evBoxOk 6 ⟨335, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_55 :
    lm1Cap05ba_evBoxOk 6 ⟨339, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_56 :
    lm1Cap05ba_evBoxOk 6 ⟨343, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_57 :
    lm1Cap05ba_evBoxOk 6 ⟨347, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_58 :
    lm1Cap05ba_evBoxOk 6 ⟨351, 359, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_59 :
    lm1Cap05ba_evBoxOk 6 ⟨359, 367, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_60 :
    lm1Cap05ba_evBoxOk 6 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_61 :
    lm1Cap05ba_evBoxOk 6 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_62 :
    lm1Cap05ba_evBoxOk 6 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_63 :
    lm1Cap05ba_evBoxOk 6 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_64 :
    lm1Cap05ba_evBoxOk 6 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_65 :
    lm1Cap05ba_evBoxOk 6 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_66 :
    lm1Cap05ba_evBoxOk 6 ⟨415, 423, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_67 :
    lm1Cap05ba_evBoxOk 6 ⟨423, 431, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_68 :
    lm1Cap05ba_evBoxOk 6 ⟨431, 439, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_69 :
    lm1Cap05ba_evBoxOk 6 ⟨439, 447, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_70 :
    lm1Cap05ba_evBoxOk 6 ⟨447, 463, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_71 :
    lm1Cap05ba_evBoxOk 6 ⟨463, 479, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_72 :
    lm1Cap05ba_evBoxOk 6 ⟨479, 495, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_73 :
    lm1Cap05ba_evBoxOk 6 ⟨495, 511, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_74 :
    lm1Cap05ba_evBoxOk 6 ⟨511, 527, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_75 :
    lm1Cap05ba_evBoxOk 6 ⟨527, 543, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_76 :
    lm1Cap05ba_evBoxOk 6 ⟨543, 559, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_77 :
    lm1Cap05ba_evBoxOk 6 ⟨559, 575, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_78 :
    lm1Cap05ba_evBoxOk 6 ⟨575, 591, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_79 :
    lm1Cap05ba_evBoxOk 6 ⟨591, 607, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_80 :
    lm1Cap05ba_evBoxOk 6 ⟨607, 623, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_81 :
    lm1Cap05ba_evBoxOk 6 ⟨623, 639, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_82 :
    lm1Cap05ba_evBoxOk 6 ⟨639, 655, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_83 :
    lm1Cap05ba_evBoxOk 6 ⟨655, 687, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_84 :
    lm1Cap05ba_evBoxOk 6 ⟨687, 719, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_85 :
    lm1Cap05ba_evBoxOk 6 ⟨719, 751, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_86 :
    lm1Cap05ba_evBoxOk 6 ⟨751, 783, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_87 :
    lm1Cap05ba_evBoxOk 6 ⟨783, 815, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_88 :
    lm1Cap05ba_evBoxOk 6 ⟨815, 847, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_89 :
    lm1Cap05ba_evBoxOk 6 ⟨847, 879, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_90 :
    lm1Cap05ba_evBoxOk 6 ⟨879, 911, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_91 :
    lm1Cap05ba_evBoxOk 6 ⟨911, 943, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_92 :
    lm1Cap05ba_evBoxOk 6 ⟨943, 975, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_93 :
    lm1Cap05ba_evBoxOk 6 ⟨975, 1007, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_94 :
    lm1Cap05ba_evBoxOk 6 ⟨1007, 1039, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_95 :
    lm1Cap05ba_evBoxOk 6 ⟨1039, 1071, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_96 :
    lm1Cap05ba_evBoxOk 6 ⟨1071, 1103, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_97 :
    lm1Cap05ba_evBoxOk 6 ⟨1103, 1167, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_98 :
    lm1Cap05ba_evBoxOk 6 ⟨2334, 2447, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_99 :
    lm1Cap05ba_evBoxOk 6 ⟨2447, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      6 40 1
      367 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      6 40 1
      7 1 (lm1Cap05ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_59 <|
  hr
private theorem lm1Cap05ba_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      6 40 1
      367 32 lm1Cap05ba_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev6_99 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1Cap05ba_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      6 40 1
      7 1 lm1Cap05ba_ev6_boxes = true :=
  lm1Cap05ba_ev6_ok_s0 <|
  lm1Cap05ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
