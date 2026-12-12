/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_ev6_0 :
    lm1CapSl0_evBoxOk 6 ⟨112, 113, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_1 :
    lm1CapSl0_evBoxOk 6 ⟨113, 114, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_2 :
    lm1CapSl0_evBoxOk 6 ⟨114, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_3 :
    lm1CapSl0_evBoxOk 6 ⟨115, 116, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_4 :
    lm1CapSl0_evBoxOk 6 ⟨116, 117, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_5 :
    lm1CapSl0_evBoxOk 6 ⟨117, 118, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_6 :
    lm1CapSl0_evBoxOk 6 ⟨118, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_7 :
    lm1CapSl0_evBoxOk 6 ⟨119, 120, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_8 :
    lm1CapSl0_evBoxOk 6 ⟨120, 121, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_9 :
    lm1CapSl0_evBoxOk 6 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_10 :
    lm1CapSl0_evBoxOk 6 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_11 :
    lm1CapSl0_evBoxOk 6 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_12 :
    lm1CapSl0_evBoxOk 6 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_13 :
    lm1CapSl0_evBoxOk 6 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_14 :
    lm1CapSl0_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_15 :
    lm1CapSl0_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_16 :
    lm1CapSl0_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_17 :
    lm1CapSl0_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_18 :
    lm1CapSl0_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_19 :
    lm1CapSl0_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_20 :
    lm1CapSl0_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_21 :
    lm1CapSl0_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_22 :
    lm1CapSl0_evBoxOk 6 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_23 :
    lm1CapSl0_evBoxOk 6 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_24 :
    lm1CapSl0_evBoxOk 6 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_25 :
    lm1CapSl0_evBoxOk 6 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_26 :
    lm1CapSl0_evBoxOk 6 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_27 :
    lm1CapSl0_evBoxOk 6 ⟨139, 140, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_28 :
    lm1CapSl0_evBoxOk 6 ⟨140, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_29 :
    lm1CapSl0_evBoxOk 6 ⟨141, 142, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_30 :
    lm1CapSl0_evBoxOk 6 ⟨71, 72, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_31 :
    lm1CapSl0_evBoxOk 6 ⟨72, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_32 :
    lm1CapSl0_evBoxOk 6 ⟨73, 74, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_33 :
    lm1CapSl0_evBoxOk 6 ⟨74, 75, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_34 :
    lm1CapSl0_evBoxOk 6 ⟨75, 76, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_35 :
    lm1CapSl0_evBoxOk 6 ⟨76, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_36 :
    lm1CapSl0_evBoxOk 6 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_37 :
    lm1CapSl0_evBoxOk 6 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_38 :
    lm1CapSl0_evBoxOk 6 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_39 :
    lm1CapSl0_evBoxOk 6 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_40 :
    lm1CapSl0_evBoxOk 6 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_41 :
    lm1CapSl0_evBoxOk 6 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_42 :
    lm1CapSl0_evBoxOk 6 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_43 :
    lm1CapSl0_evBoxOk 6 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_44 :
    lm1CapSl0_evBoxOk 6 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_45 :
    lm1CapSl0_evBoxOk 6 ⟨43, 44, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_46 :
    lm1CapSl0_evBoxOk 6 ⟨44, 45, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_47 :
    lm1CapSl0_evBoxOk 6 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_48 :
    lm1CapSl0_evBoxOk 6 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_49 :
    lm1CapSl0_evBoxOk 6 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_50 :
    lm1CapSl0_evBoxOk 6 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_51 :
    lm1CapSl0_evBoxOk 6 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_52 :
    lm1CapSl0_evBoxOk 6 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_53 :
    lm1CapSl0_evBoxOk 6 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_54 :
    lm1CapSl0_evBoxOk 6 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_55 :
    lm1CapSl0_evBoxOk 6 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_56 :
    lm1CapSl0_evBoxOk 6 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_57 :
    lm1CapSl0_evBoxOk 6 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_58 :
    lm1CapSl0_evBoxOk 6 ⟨28, 29, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_59 :
    lm1CapSl0_evBoxOk 6 ⟨29, 30, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_60 :
    lm1CapSl0_evBoxOk 6 ⟨30, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_61 :
    lm1CapSl0_evBoxOk 6 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_62 :
    lm1CapSl0_evBoxOk 6 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_63 :
    lm1CapSl0_evBoxOk 6 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_64 :
    lm1CapSl0_evBoxOk 6 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_65 :
    lm1CapSl0_evBoxOk 6 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_66 :
    lm1CapSl0_evBoxOk 6 ⟨36, 37, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_67 :
    lm1CapSl0_evBoxOk 6 ⟨37, 38, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_68 :
    lm1CapSl0_evBoxOk 6 ⟨38, 39, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_69 :
    lm1CapSl0_evBoxOk 6 ⟨39, 40, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_70 :
    lm1CapSl0_evBoxOk 6 ⟨40, 41, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_71 :
    lm1CapSl0_evBoxOk 6 ⟨41, 43, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_72 :
    lm1CapSl0_evBoxOk 6 ⟨43, 45, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_73 :
    lm1CapSl0_evBoxOk 6 ⟨45, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_74 :
    lm1CapSl0_evBoxOk 6 ⟨47, 49, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_75 :
    lm1CapSl0_evBoxOk 6 ⟨49, 51, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_76 :
    lm1CapSl0_evBoxOk 6 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_77 :
    lm1CapSl0_evBoxOk 6 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_78 :
    lm1CapSl0_evBoxOk 6 ⟨55, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_79 :
    lm1CapSl0_evBoxOk 6 ⟨57, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_80 :
    lm1CapSl0_evBoxOk 6 ⟨59, 61, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_81 :
    lm1CapSl0_evBoxOk 6 ⟨61, 63, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_82 :
    lm1CapSl0_evBoxOk 6 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_83 :
    lm1CapSl0_evBoxOk 6 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_84 :
    lm1CapSl0_evBoxOk 6 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_85 :
    lm1CapSl0_evBoxOk 6 ⟨69, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_86 :
    lm1CapSl0_evBoxOk 6 ⟨146, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_87 :
    lm1CapSl0_evBoxOk 6 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      6 40 1
      30 2 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      6 40 1
      7 1 (lm1CapSl0_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_59 <|
  hr
private theorem lm1CapSl0_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      6 40 1
      30 2 lm1CapSl0_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev6_87 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl0_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      6 40 1
      7 1 lm1CapSl0_ev6_boxes = true :=
  lm1CapSl0_ev6_ok_s0 <|
  lm1CapSl0_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
