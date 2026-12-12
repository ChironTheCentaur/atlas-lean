/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_ev0_0 :
    lm200_evBoxOk 0 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_1 :
    lm200_evBoxOk 0 ⟨49, 50, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_2 :
    lm200_evBoxOk 0 ⟨50, 51, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_3 :
    lm200_evBoxOk 0 ⟨51, 52, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_4 :
    lm200_evBoxOk 0 ⟨52, 53, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_5 :
    lm200_evBoxOk 0 ⟨106, 107, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_6 :
    lm200_evBoxOk 0 ⟨107, 108, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_7 :
    lm200_evBoxOk 0 ⟨108, 109, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_8 :
    lm200_evBoxOk 0 ⟨109, 110, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_9 :
    lm200_evBoxOk 0 ⟨55, 56, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_10 :
    lm200_evBoxOk 0 ⟨56, 57, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_11 :
    lm200_evBoxOk 0 ⟨57, 58, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_12 :
    lm200_evBoxOk 0 ⟨58, 59, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_13 :
    lm200_evBoxOk 0 ⟨59, 60, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_14 :
    lm200_evBoxOk 0 ⟨30, 31, 8, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_15 :
    lm200_evBoxOk 0 ⟨31, 32, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_16 :
    lm200_evBoxOk 0 ⟨32, 33, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_17 :
    lm200_evBoxOk 0 ⟨33, 34, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_18 :
    lm200_evBoxOk 0 ⟨34, 35, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_19 :
    lm200_evBoxOk 0 ⟨35, 36, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_20 :
    lm200_evBoxOk 0 ⟨36, 37, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_21 :
    lm200_evBoxOk 0 ⟨37, 38, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_22 :
    lm200_evBoxOk 0 ⟨38, 39, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_23 :
    lm200_evBoxOk 0 ⟨39, 40, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_24 :
    lm200_evBoxOk 0 ⟨40, 41, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_25 :
    lm200_evBoxOk 0 ⟨41, 42, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_26 :
    lm200_evBoxOk 0 ⟨42, 43, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_27 :
    lm200_evBoxOk 0 ⟨43, 44, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_28 :
    lm200_evBoxOk 0 ⟨44, 45, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_29 :
    lm200_evBoxOk 0 ⟨45, 46, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_30 :
    lm200_evBoxOk 0 ⟨46, 47, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_31 :
    lm200_evBoxOk 0 ⟨47, 48, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_32 :
    lm200_evBoxOk 0 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_33 :
    lm200_evBoxOk 0 ⟨49, 50, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_34 :
    lm200_evBoxOk 0 ⟨50, 51, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_35 :
    lm200_evBoxOk 0 ⟨51, 52, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_36 :
    lm200_evBoxOk 0 ⟨52, 53, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_37 :
    lm200_evBoxOk 0 ⟨53, 54, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_38 :
    lm200_evBoxOk 0 ⟨54, 55, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_39 :
    lm200_evBoxOk 0 ⟨55, 56, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_40 :
    lm200_evBoxOk 0 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_41 :
    lm200_evBoxOk 0 ⟨57, 58, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_42 :
    lm200_evBoxOk 0 ⟨29, 30, 4, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_43 :
    lm200_evBoxOk 0 ⟨30, 31, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_44 :
    lm200_evBoxOk 0 ⟨31, 32, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_45 :
    lm200_evBoxOk 0 ⟨32, 33, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_46 :
    lm200_evBoxOk 0 ⟨33, 34, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_47 :
    lm200_evBoxOk 0 ⟨34, 35, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_48 :
    lm200_evBoxOk 0 ⟨35, 36, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_49 :
    lm200_evBoxOk 0 ⟨36, 37, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_50 :
    lm200_evBoxOk 0 ⟨37, 38, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_51 :
    lm200_evBoxOk 0 ⟨38, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_52 :
    lm200_evBoxOk 0 ⟨39, 40, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_53 :
    lm200_evBoxOk 0 ⟨40, 41, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_54 :
    lm200_evBoxOk 0 ⟨41, 42, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_55 :
    lm200_evBoxOk 0 ⟨42, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_56 :
    lm200_evBoxOk 0 ⟨43, 44, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_57 :
    lm200_evBoxOk 0 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_58 :
    lm200_evBoxOk 0 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_59 :
    lm200_evBoxOk 0 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_60 :
    lm200_evBoxOk 0 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_61 :
    lm200_evBoxOk 0 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_62 :
    lm200_evBoxOk 0 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_63 :
    lm200_evBoxOk 0 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_64 :
    lm200_evBoxOk 0 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_65 :
    lm200_evBoxOk 0 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_66 :
    lm200_evBoxOk 0 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_67 :
    lm200_evBoxOk 0 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_68 :
    lm200_evBoxOk 0 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_69 :
    lm200_evBoxOk 0 ⟨56, 57, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_70 :
    lm200_evBoxOk 0 ⟨57, 59, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_71 :
    lm200_evBoxOk 0 ⟨59, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_72 :
    lm200_evBoxOk 0 ⟨61, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_73 :
    lm200_evBoxOk 0 ⟨63, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_74 :
    lm200_evBoxOk 0 ⟨65, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_75 :
    lm200_evBoxOk 0 ⟨67, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_76 :
    lm200_evBoxOk 0 ⟨69, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_77 :
    lm200_evBoxOk 0 ⟨71, 73, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_78 :
    lm200_evBoxOk 0 ⟨73, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_79 :
    lm200_evBoxOk 0 ⟨75, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_80 :
    lm200_evBoxOk 0 ⟨77, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_81 :
    lm200_evBoxOk 0 ⟨79, 81, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_82 :
    lm200_evBoxOk 0 ⟨81, 83, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_83 :
    lm200_evBoxOk 0 ⟨83, 85, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_84 :
    lm200_evBoxOk 0 ⟨85, 87, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_85 :
    lm200_evBoxOk 0 ⟨87, 89, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_86 :
    lm200_evBoxOk 0 ⟨89, 91, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_87 :
    lm200_evBoxOk 0 ⟨91, 95, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_88 :
    lm200_evBoxOk 0 ⟨95, 99, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_89 :
    lm200_evBoxOk 0 ⟨99, 103, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_90 :
    lm200_evBoxOk 0 ⟨103, 107, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_91 :
    lm200_evBoxOk 0 ⟨107, 111, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_92 :
    lm200_evBoxOk 0 ⟨111, 115, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev0_93 :
    lm200_evBoxOk 0 ⟨115, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_94 :
    lm200_evBoxOk 0 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_95 :
    lm200_evBoxOk 0 ⟨123, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_96 :
    lm200_evBoxOk 0 ⟨127, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_97 :
    lm200_evBoxOk 0 ⟨131, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_98 :
    lm200_evBoxOk 0 ⟨135, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_99 :
    lm200_evBoxOk 0 ⟨139, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_100 :
    lm200_evBoxOk 0 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_101 :
    lm200_evBoxOk 0 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_102 :
    lm200_evBoxOk 0 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_103 :
    lm200_evBoxOk 0 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev0_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      0 40 1
      47 4 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      0 40 1
      3 1 (lm200_ev0_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_59 <|
  hr
private theorem lm200_ev0_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      0 40 1
      47 4 lm200_ev0_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev0_103 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm200_ev0_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      0 40 1
      3 1 lm200_ev0_boxes = true :=
  lm200_ev0_ok_s0 <|
  lm200_ev0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
