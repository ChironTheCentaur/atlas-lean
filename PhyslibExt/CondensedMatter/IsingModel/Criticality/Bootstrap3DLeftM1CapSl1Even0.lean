/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl1Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.501828125, 0.501875] x [1.1055, 1.1205]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1CapSl1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl1_ev0_0 :
    lm1CapSl1_evBoxOk 0 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_1 :
    lm1CapSl1_evBoxOk 0 ⟨49, 50, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_2 :
    lm1CapSl1_evBoxOk 0 ⟨50, 51, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_3 :
    lm1CapSl1_evBoxOk 0 ⟨51, 52, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_4 :
    lm1CapSl1_evBoxOk 0 ⟨52, 53, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_5 :
    lm1CapSl1_evBoxOk 0 ⟨53, 54, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_6 :
    lm1CapSl1_evBoxOk 0 ⟨108, 109, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_7 :
    lm1CapSl1_evBoxOk 0 ⟨109, 110, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_8 :
    lm1CapSl1_evBoxOk 0 ⟨55, 56, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_9 :
    lm1CapSl1_evBoxOk 0 ⟨56, 57, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_10 :
    lm1CapSl1_evBoxOk 0 ⟨57, 58, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_11 :
    lm1CapSl1_evBoxOk 0 ⟨58, 59, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_12 :
    lm1CapSl1_evBoxOk 0 ⟨59, 61, 16, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_13 :
    lm1CapSl1_evBoxOk 0 ⟨61, 63, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_14 :
    lm1CapSl1_evBoxOk 0 ⟨63, 65, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_15 :
    lm1CapSl1_evBoxOk 0 ⟨65, 67, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_16 :
    lm1CapSl1_evBoxOk 0 ⟨67, 69, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_17 :
    lm1CapSl1_evBoxOk 0 ⟨69, 71, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_18 :
    lm1CapSl1_evBoxOk 0 ⟨71, 73, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_19 :
    lm1CapSl1_evBoxOk 0 ⟨73, 75, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_20 :
    lm1CapSl1_evBoxOk 0 ⟨75, 77, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_21 :
    lm1CapSl1_evBoxOk 0 ⟨77, 79, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_22 :
    lm1CapSl1_evBoxOk 0 ⟨79, 81, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_23 :
    lm1CapSl1_evBoxOk 0 ⟨81, 83, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_24 :
    lm1CapSl1_evBoxOk 0 ⟨83, 85, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_25 :
    lm1CapSl1_evBoxOk 0 ⟨85, 89, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_26 :
    lm1CapSl1_evBoxOk 0 ⟨89, 93, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_27 :
    lm1CapSl1_evBoxOk 0 ⟨93, 97, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_28 :
    lm1CapSl1_evBoxOk 0 ⟨97, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_29 :
    lm1CapSl1_evBoxOk 0 ⟨101, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_30 :
    lm1CapSl1_evBoxOk 0 ⟨105, 109, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_31 :
    lm1CapSl1_evBoxOk 0 ⟨109, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_32 :
    lm1CapSl1_evBoxOk 0 ⟨113, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_33 :
    lm1CapSl1_evBoxOk 0 ⟨115, 117, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_34 :
    lm1CapSl1_evBoxOk 0 ⟨117, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_35 :
    lm1CapSl1_evBoxOk 0 ⟨119, 121, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_36 :
    lm1CapSl1_evBoxOk 0 ⟨121, 123, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_37 :
    lm1CapSl1_evBoxOk 0 ⟨123, 125, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_38 :
    lm1CapSl1_evBoxOk 0 ⟨125, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_39 :
    lm1CapSl1_evBoxOk 0 ⟨127, 129, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_40 :
    lm1CapSl1_evBoxOk 0 ⟨129, 131, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_41 :
    lm1CapSl1_evBoxOk 0 ⟨131, 135, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_42 :
    lm1CapSl1_evBoxOk 0 ⟨135, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_43 :
    lm1CapSl1_evBoxOk 0 ⟨139, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_44 :
    lm1CapSl1_evBoxOk 0 ⟨143, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_45 :
    lm1CapSl1_evBoxOk 0 ⟨147, 151, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_46 :
    lm1CapSl1_evBoxOk 0 ⟨151, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_47 :
    lm1CapSl1_evBoxOk 0 ⟨155, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_48 :
    lm1CapSl1_evBoxOk 0 ⟨159, 163, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_49 :
    lm1CapSl1_evBoxOk 0 ⟨163, 167, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_50 :
    lm1CapSl1_evBoxOk 0 ⟨167, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_51 :
    lm1CapSl1_evBoxOk 0 ⟨171, 175, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_52 :
    lm1CapSl1_evBoxOk 0 ⟨175, 179, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_53 :
    lm1CapSl1_evBoxOk 0 ⟨179, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_54 :
    lm1CapSl1_evBoxOk 0 ⟨183, 187, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_55 :
    lm1CapSl1_evBoxOk 0 ⟨187, 191, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_56 :
    lm1CapSl1_evBoxOk 0 ⟨191, 195, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_57 :
    lm1CapSl1_evBoxOk 0 ⟨195, 199, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_58 :
    lm1CapSl1_evBoxOk 0 ⟨199, 203, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_59 :
    lm1CapSl1_evBoxOk 0 ⟨203, 211, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_60 :
    lm1CapSl1_evBoxOk 0 ⟨211, 219, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_61 :
    lm1CapSl1_evBoxOk 0 ⟨219, 227, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_62 :
    lm1CapSl1_evBoxOk 0 ⟨227, 235, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_63 :
    lm1CapSl1_evBoxOk 0 ⟨235, 243, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_64 :
    lm1CapSl1_evBoxOk 0 ⟨243, 251, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_65 :
    lm1CapSl1_evBoxOk 0 ⟨251, 259, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_66 :
    lm1CapSl1_evBoxOk 0 ⟨259, 267, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_67 :
    lm1CapSl1_evBoxOk 0 ⟨267, 275, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_68 :
    lm1CapSl1_evBoxOk 0 ⟨275, 283, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_69 :
    lm1CapSl1_evBoxOk 0 ⟨283, 291, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_70 :
    lm1CapSl1_evBoxOk 0 ⟨291, 299, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_71 :
    lm1CapSl1_evBoxOk 0 ⟨299, 307, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_72 :
    lm1CapSl1_evBoxOk 0 ⟨307, 315, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_73 :
    lm1CapSl1_evBoxOk 0 ⟨315, 331, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_74 :
    lm1CapSl1_evBoxOk 0 ⟨331, 347, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_75 :
    lm1CapSl1_evBoxOk 0 ⟨347, 363, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_76 :
    lm1CapSl1_evBoxOk 0 ⟨363, 379, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_77 :
    lm1CapSl1_evBoxOk 0 ⟨379, 395, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_78 :
    lm1CapSl1_evBoxOk 0 ⟨395, 411, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_79 :
    lm1CapSl1_evBoxOk 0 ⟨411, 427, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_80 :
    lm1CapSl1_evBoxOk 0 ⟨427, 443, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_81 :
    lm1CapSl1_evBoxOk 0 ⟨443, 459, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_82 :
    lm1CapSl1_evBoxOk 0 ⟨459, 475, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_83 :
    lm1CapSl1_evBoxOk 0 ⟨475, 491, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_84 :
    lm1CapSl1_evBoxOk 0 ⟨491, 507, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_85 :
    lm1CapSl1_evBoxOk 0 ⟨507, 523, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_86 :
    lm1CapSl1_evBoxOk 0 ⟨523, 539, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_87 :
    lm1CapSl1_evBoxOk 0 ⟨539, 555, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_88 :
    lm1CapSl1_evBoxOk 0 ⟨555, 587, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_89 :
    lm1CapSl1_evBoxOk 0 ⟨1174, 1227, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_90 :
    lm1CapSl1_evBoxOk 0 ⟨1227, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev0_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      0 40 1
      211 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      0 40 1
      3 1 (lm1CapSl1_ev0_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_59 <|
  hr
private theorem lm1CapSl1_ev0_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      0 40 1
      211 16 lm1CapSl1_ev0_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev0_90 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl1_ev0_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      0 40 1
      3 1 lm1CapSl1_ev0_boxes = true :=
  lm1CapSl1_ev0_ok_s0 <|
  lm1CapSl1_ev0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
