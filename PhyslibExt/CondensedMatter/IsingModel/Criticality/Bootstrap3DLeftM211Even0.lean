/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM211Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5045, 0.5060] x [1.1025, 1.1150]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm211` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm211_ev0_0 :
    lm211_evBoxOk 0 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_1 :
    lm211_evBoxOk 0 ⟨49, 50, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_2 :
    lm211_evBoxOk 0 ⟨50, 51, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_3 :
    lm211_evBoxOk 0 ⟨51, 52, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_4 :
    lm211_evBoxOk 0 ⟨104, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_5 :
    lm211_evBoxOk 0 ⟨105, 106, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_6 :
    lm211_evBoxOk 0 ⟨106, 107, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_7 :
    lm211_evBoxOk 0 ⟨107, 108, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_8 :
    lm211_evBoxOk 0 ⟨108, 109, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_9 :
    lm211_evBoxOk 0 ⟨109, 110, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_10 :
    lm211_evBoxOk 0 ⟨110, 111, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_11 :
    lm211_evBoxOk 0 ⟨111, 112, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_12 :
    lm211_evBoxOk 0 ⟨56, 57, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_13 :
    lm211_evBoxOk 0 ⟨57, 58, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_14 :
    lm211_evBoxOk 0 ⟨58, 59, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_15 :
    lm211_evBoxOk 0 ⟨59, 60, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_16 :
    lm211_evBoxOk 0 ⟨30, 31, 8, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_17 :
    lm211_evBoxOk 0 ⟨31, 32, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_18 :
    lm211_evBoxOk 0 ⟨32, 33, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_19 :
    lm211_evBoxOk 0 ⟨33, 34, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_20 :
    lm211_evBoxOk 0 ⟨34, 35, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_21 :
    lm211_evBoxOk 0 ⟨35, 36, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_22 :
    lm211_evBoxOk 0 ⟨36, 37, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_23 :
    lm211_evBoxOk 0 ⟨37, 38, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_24 :
    lm211_evBoxOk 0 ⟨38, 39, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_25 :
    lm211_evBoxOk 0 ⟨39, 40, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_26 :
    lm211_evBoxOk 0 ⟨40, 41, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_27 :
    lm211_evBoxOk 0 ⟨41, 42, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_28 :
    lm211_evBoxOk 0 ⟨42, 43, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_29 :
    lm211_evBoxOk 0 ⟨43, 44, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_30 :
    lm211_evBoxOk 0 ⟨44, 45, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_31 :
    lm211_evBoxOk 0 ⟨45, 46, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_32 :
    lm211_evBoxOk 0 ⟨46, 47, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_33 :
    lm211_evBoxOk 0 ⟨47, 48, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_34 :
    lm211_evBoxOk 0 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_35 :
    lm211_evBoxOk 0 ⟨49, 50, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_36 :
    lm211_evBoxOk 0 ⟨50, 51, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_37 :
    lm211_evBoxOk 0 ⟨51, 52, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_38 :
    lm211_evBoxOk 0 ⟨52, 53, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_39 :
    lm211_evBoxOk 0 ⟨53, 54, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_40 :
    lm211_evBoxOk 0 ⟨54, 55, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_41 :
    lm211_evBoxOk 0 ⟨55, 56, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_42 :
    lm211_evBoxOk 0 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_43 :
    lm211_evBoxOk 0 ⟨57, 58, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_44 :
    lm211_evBoxOk 0 ⟨58, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_45 :
    lm211_evBoxOk 0 ⟨59, 60, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_46 :
    lm211_evBoxOk 0 ⟨60, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_47 :
    lm211_evBoxOk 0 ⟨61, 63, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_48 :
    lm211_evBoxOk 0 ⟨63, 65, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_49 :
    lm211_evBoxOk 0 ⟨65, 67, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_50 :
    lm211_evBoxOk 0 ⟨67, 69, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_51 :
    lm211_evBoxOk 0 ⟨69, 71, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_52 :
    lm211_evBoxOk 0 ⟨71, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_53 :
    lm211_evBoxOk 0 ⟨73, 75, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_54 :
    lm211_evBoxOk 0 ⟨75, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_55 :
    lm211_evBoxOk 0 ⟨77, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_56 :
    lm211_evBoxOk 0 ⟨79, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_57 :
    lm211_evBoxOk 0 ⟨81, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_58 :
    lm211_evBoxOk 0 ⟨83, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_59 :
    lm211_evBoxOk 0 ⟨85, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_60 :
    lm211_evBoxOk 0 ⟨87, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_61 :
    lm211_evBoxOk 0 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_62 :
    lm211_evBoxOk 0 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_63 :
    lm211_evBoxOk 0 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_64 :
    lm211_evBoxOk 0 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_65 :
    lm211_evBoxOk 0 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_66 :
    lm211_evBoxOk 0 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_67 :
    lm211_evBoxOk 0 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_68 :
    lm211_evBoxOk 0 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_69 :
    lm211_evBoxOk 0 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_70 :
    lm211_evBoxOk 0 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_71 :
    lm211_evBoxOk 0 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_72 :
    lm211_evBoxOk 0 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_73 :
    lm211_evBoxOk 0 ⟨113, 115, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_74 :
    lm211_evBoxOk 0 ⟨115, 119, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_75 :
    lm211_evBoxOk 0 ⟨119, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_76 :
    lm211_evBoxOk 0 ⟨123, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_77 :
    lm211_evBoxOk 0 ⟨127, 131, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_78 :
    lm211_evBoxOk 0 ⟨131, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_79 :
    lm211_evBoxOk 0 ⟨135, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_80 :
    lm211_evBoxOk 0 ⟨139, 143, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_81 :
    lm211_evBoxOk 0 ⟨143, 147, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_82 :
    lm211_evBoxOk 0 ⟨147, 151, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_83 :
    lm211_evBoxOk 0 ⟨151, 155, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_84 :
    lm211_evBoxOk 0 ⟨155, 159, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_85 :
    lm211_evBoxOk 0 ⟨159, 163, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_86 :
    lm211_evBoxOk 0 ⟨163, 167, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_87 :
    lm211_evBoxOk 0 ⟨167, 171, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_88 :
    lm211_evBoxOk 0 ⟨171, 175, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_89 :
    lm211_evBoxOk 0 ⟨175, 179, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_90 :
    lm211_evBoxOk 0 ⟨179, 183, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_91 :
    lm211_evBoxOk 0 ⟨183, 191, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_92 :
    lm211_evBoxOk 0 ⟨191, 199, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_93 :
    lm211_evBoxOk 0 ⟨199, 207, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_94 :
    lm211_evBoxOk 0 ⟨207, 215, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_95 :
    lm211_evBoxOk 0 ⟨215, 223, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_96 :
    lm211_evBoxOk 0 ⟨223, 231, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm211_ev0_97 :
    lm211_evBoxOk 0 ⟨231, 239, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_98 :
    lm211_evBoxOk 0 ⟨239, 247, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_99 :
    lm211_evBoxOk 0 ⟨247, 255, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_100 :
    lm211_evBoxOk 0 ⟨255, 263, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_101 :
    lm211_evBoxOk 0 ⟨263, 271, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_102 :
    lm211_evBoxOk 0 ⟨271, 279, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_103 :
    lm211_evBoxOk 0 ⟨279, 287, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_104 :
    lm211_evBoxOk 0 ⟨287, 295, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_105 :
    lm211_evBoxOk 0 ⟨295, 303, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_106 :
    lm211_evBoxOk 0 ⟨303, 311, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_107 :
    lm211_evBoxOk 0 ⟨311, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm211_ev0_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_m11 lm211_m12 lm211_m22
      lm211_m11Col lm211_m12Col lm211_m22Col
      lm211_hsI lm211_hσI lm211_heI
      0 40 1
      87 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_m11 lm211_m12 lm211_m22
      lm211_m11Col lm211_m12Col lm211_m22Col
      lm211_hsI lm211_hσI lm211_heI
      0 40 1
      3 1 (lm211_ev0_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_59 <|
  hr
private theorem lm211_ev0_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_m11 lm211_m12 lm211_m22
      lm211_m11Col lm211_m12Col lm211_m22Col
      lm211_hsI lm211_hσI lm211_heI
      0 40 1
      87 8 lm211_ev0_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm211_ev0_107 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm211_ev0_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_m11 lm211_m12 lm211_m22
      lm211_m11Col lm211_m12Col lm211_m22Col
      lm211_hsI lm211_hσI lm211_heI
      0 40 1
      3 1 lm211_ev0_boxes = true :=
  lm211_ev0_ok_s0 <|
  lm211_ev0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
