/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.501828125, 0.501875] x [1.0900, 1.0905]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1HiCapGap` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1HiCapGap_ev4_0 :
    lm1HiCapGap_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_1 :
    lm1HiCapGap_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_2 :
    lm1HiCapGap_evBoxOk 4 ⟨41, 42, 8, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_3 :
    lm1HiCapGap_evBoxOk 4 ⟨42, 43, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_4 :
    lm1HiCapGap_evBoxOk 4 ⟨86, 87, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_5 :
    lm1HiCapGap_evBoxOk 4 ⟨87, 88, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_6 :
    lm1HiCapGap_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_7 :
    lm1HiCapGap_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_8 :
    lm1HiCapGap_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_9 :
    lm1HiCapGap_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_10 :
    lm1HiCapGap_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_11 :
    lm1HiCapGap_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_12 :
    lm1HiCapGap_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_13 :
    lm1HiCapGap_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_14 :
    lm1HiCapGap_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_15 :
    lm1HiCapGap_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_16 :
    lm1HiCapGap_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_17 :
    lm1HiCapGap_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_18 :
    lm1HiCapGap_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_19 :
    lm1HiCapGap_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_20 :
    lm1HiCapGap_evBoxOk 4 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_21 :
    lm1HiCapGap_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_22 :
    lm1HiCapGap_evBoxOk 4 ⟨104, 105, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_23 :
    lm1HiCapGap_evBoxOk 4 ⟨210, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_24 :
    lm1HiCapGap_evBoxOk 4 ⟨211, 212, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_25 :
    lm1HiCapGap_evBoxOk 4 ⟨212, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_26 :
    lm1HiCapGap_evBoxOk 4 ⟨213, 214, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_27 :
    lm1HiCapGap_evBoxOk 4 ⟨214, 215, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_28 :
    lm1HiCapGap_evBoxOk 4 ⟨430, 431, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_29 :
    lm1HiCapGap_evBoxOk 4 ⟨431, 432, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_30 :
    lm1HiCapGap_evBoxOk 4 ⟨432, 433, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_31 :
    lm1HiCapGap_evBoxOk 4 ⟨433, 434, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_32 :
    lm1HiCapGap_evBoxOk 4 ⟨434, 435, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_33 :
    lm1HiCapGap_evBoxOk 4 ⟨435, 436, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_34 :
    lm1HiCapGap_evBoxOk 4 ⟨436, 437, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_35 :
    lm1HiCapGap_evBoxOk 4 ⟨437, 438, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_36 :
    lm1HiCapGap_evBoxOk 4 ⟨438, 439, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_37 :
    lm1HiCapGap_evBoxOk 4 ⟨439, 441, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_38 :
    lm1HiCapGap_evBoxOk 4 ⟨441, 443, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_39 :
    lm1HiCapGap_evBoxOk 4 ⟨443, 445, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_40 :
    lm1HiCapGap_evBoxOk 4 ⟨445, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_41 :
    lm1HiCapGap_evBoxOk 4 ⟨447, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_42 :
    lm1HiCapGap_evBoxOk 4 ⟨449, 453, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_43 :
    lm1HiCapGap_evBoxOk 4 ⟨453, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_44 :
    lm1HiCapGap_evBoxOk 4 ⟨457, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_45 :
    lm1HiCapGap_evBoxOk 4 ⟨461, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_46 :
    lm1HiCapGap_evBoxOk 4 ⟨465, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_47 :
    lm1HiCapGap_evBoxOk 4 ⟨469, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_48 :
    lm1HiCapGap_evBoxOk 4 ⟨473, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_49 :
    lm1HiCapGap_evBoxOk 4 ⟨481, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_50 :
    lm1HiCapGap_evBoxOk 4 ⟨489, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_51 :
    lm1HiCapGap_evBoxOk 4 ⟨497, 505, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_52 :
    lm1HiCapGap_evBoxOk 4 ⟨505, 513, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_53 :
    lm1HiCapGap_evBoxOk 4 ⟨513, 521, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_54 :
    lm1HiCapGap_evBoxOk 4 ⟨521, 529, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_55 :
    lm1HiCapGap_evBoxOk 4 ⟨529, 545, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_56 :
    lm1HiCapGap_evBoxOk 4 ⟨545, 561, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_57 :
    lm1HiCapGap_evBoxOk 4 ⟨561, 577, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_58 :
    lm1HiCapGap_evBoxOk 4 ⟨577, 593, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_59 :
    lm1HiCapGap_evBoxOk 4 ⟨593, 609, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_60 :
    lm1HiCapGap_evBoxOk 4 ⟨609, 625, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_61 :
    lm1HiCapGap_evBoxOk 4 ⟨625, 641, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_62 :
    lm1HiCapGap_evBoxOk 4 ⟨641, 673, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_63 :
    lm1HiCapGap_evBoxOk 4 ⟨673, 705, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_64 :
    lm1HiCapGap_evBoxOk 4 ⟨705, 737, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_65 :
    lm1HiCapGap_evBoxOk 4 ⟨737, 769, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_66 :
    lm1HiCapGap_evBoxOk 4 ⟨769, 801, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_67 :
    lm1HiCapGap_evBoxOk 4 ⟨801, 833, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_68 :
    lm1HiCapGap_evBoxOk 4 ⟨833, 865, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_69 :
    lm1HiCapGap_evBoxOk 4 ⟨865, 897, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_70 :
    lm1HiCapGap_evBoxOk 4 ⟨897, 929, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_71 :
    lm1HiCapGap_evBoxOk 4 ⟨929, 993, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_72 :
    lm1HiCapGap_evBoxOk 4 ⟨993, 1057, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_73 :
    lm1HiCapGap_evBoxOk 4 ⟨1057, 1121, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_74 :
    lm1HiCapGap_evBoxOk 4 ⟨1121, 1185, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_75 :
    lm1HiCapGap_evBoxOk 4 ⟨1185, 1249, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_76 :
    lm1HiCapGap_evBoxOk 4 ⟨1249, 1313, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_77 :
    lm1HiCapGap_evBoxOk 4 ⟨1313, 1377, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_78 :
    lm1HiCapGap_evBoxOk 4 ⟨1377, 1441, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_79 :
    lm1HiCapGap_evBoxOk 4 ⟨1441, 1505, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_80 :
    lm1HiCapGap_evBoxOk 4 ⟨1505, 1633, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_81 :
    lm1HiCapGap_evBoxOk 4 ⟨1633, 1761, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_82 :
    lm1HiCapGap_evBoxOk 4 ⟨1761, 1889, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_83 :
    lm1HiCapGap_evBoxOk 4 ⟨1889, 2017, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_84 :
    lm1HiCapGap_evBoxOk 4 ⟨2017, 2145, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_85 :
    lm1HiCapGap_evBoxOk 4 ⟨2145, 2273, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_86 :
    lm1HiCapGap_evBoxOk 4 ⟨2273, 2401, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_87 :
    lm1HiCapGap_evBoxOk 4 ⟨2401, 2560, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      lm1HiCapGap_m11Col lm1HiCapGap_m12Col lm1HiCapGap_m22Col
      lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      4 40 1
      609 64 rest = true) :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      lm1HiCapGap_m11Col lm1HiCapGap_m12Col lm1HiCapGap_m22Col
      lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      4 40 1
      5 1 (lm1HiCapGap_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_59 <|
  hr
private theorem lm1HiCapGap_ev4_ok_last :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      lm1HiCapGap_m11Col lm1HiCapGap_m12Col lm1HiCapGap_m22Col
      lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      4 40 1
      609 64 lm1HiCapGap_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_ev4_87 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1HiCapGap_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_m11 lm1HiCapGap_m12 lm1HiCapGap_m22
      lm1HiCapGap_m11Col lm1HiCapGap_m12Col lm1HiCapGap_m22Col
      lm1HiCapGap_hsI lm1HiCapGap_hσI lm1HiCapGap_heI
      4 40 1
      5 1 lm1HiCapGap_ev4_boxes = true :=
  lm1HiCapGap_ev4_ok_s0 <|
  lm1HiCapGap_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
