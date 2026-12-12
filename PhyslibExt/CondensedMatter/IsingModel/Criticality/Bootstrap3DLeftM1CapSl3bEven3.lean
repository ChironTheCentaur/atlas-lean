/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_ev6_0 :
    lm1CapSl3b_evBoxOk 6 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_1 :
    lm1CapSl3b_evBoxOk 6 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_2 :
    lm1CapSl3b_evBoxOk 6 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_3 :
    lm1CapSl3b_evBoxOk 6 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_4 :
    lm1CapSl3b_evBoxOk 6 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_5 :
    lm1CapSl3b_evBoxOk 6 ⟨233, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_6 :
    lm1CapSl3b_evBoxOk 6 ⟨235, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_7 :
    lm1CapSl3b_evBoxOk 6 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_8 :
    lm1CapSl3b_evBoxOk 6 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_9 :
    lm1CapSl3b_evBoxOk 6 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_10 :
    lm1CapSl3b_evBoxOk 6 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_11 :
    lm1CapSl3b_evBoxOk 6 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_12 :
    lm1CapSl3b_evBoxOk 6 ⟨243, 244, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_13 :
    lm1CapSl3b_evBoxOk 6 ⟨244, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_14 :
    lm1CapSl3b_evBoxOk 6 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_15 :
    lm1CapSl3b_evBoxOk 6 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_16 :
    lm1CapSl3b_evBoxOk 6 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_17 :
    lm1CapSl3b_evBoxOk 6 ⟨248, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_18 :
    lm1CapSl3b_evBoxOk 6 ⟨249, 250, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_19 :
    lm1CapSl3b_evBoxOk 6 ⟨250, 251, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_20 :
    lm1CapSl3b_evBoxOk 6 ⟨251, 252, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_21 :
    lm1CapSl3b_evBoxOk 6 ⟨252, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_22 :
    lm1CapSl3b_evBoxOk 6 ⟨253, 254, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_23 :
    lm1CapSl3b_evBoxOk 6 ⟨254, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_24 :
    lm1CapSl3b_evBoxOk 6 ⟨255, 256, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_25 :
    lm1CapSl3b_evBoxOk 6 ⟨256, 257, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_26 :
    lm1CapSl3b_evBoxOk 6 ⟨257, 258, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_27 :
    lm1CapSl3b_evBoxOk 6 ⟨258, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_28 :
    lm1CapSl3b_evBoxOk 6 ⟨259, 260, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_29 :
    lm1CapSl3b_evBoxOk 6 ⟨260, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_30 :
    lm1CapSl3b_evBoxOk 6 ⟨261, 262, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_31 :
    lm1CapSl3b_evBoxOk 6 ⟨262, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_32 :
    lm1CapSl3b_evBoxOk 6 ⟨263, 264, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_33 :
    lm1CapSl3b_evBoxOk 6 ⟨132, 133, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_34 :
    lm1CapSl3b_evBoxOk 6 ⟨133, 134, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_35 :
    lm1CapSl3b_evBoxOk 6 ⟨134, 135, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_36 :
    lm1CapSl3b_evBoxOk 6 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_37 :
    lm1CapSl3b_evBoxOk 6 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_38 :
    lm1CapSl3b_evBoxOk 6 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_39 :
    lm1CapSl3b_evBoxOk 6 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_40 :
    lm1CapSl3b_evBoxOk 6 ⟨139, 140, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_41 :
    lm1CapSl3b_evBoxOk 6 ⟨140, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_42 :
    lm1CapSl3b_evBoxOk 6 ⟨141, 142, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_43 :
    lm1CapSl3b_evBoxOk 6 ⟨142, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_44 :
    lm1CapSl3b_evBoxOk 6 ⟨143, 144, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_45 :
    lm1CapSl3b_evBoxOk 6 ⟨144, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_46 :
    lm1CapSl3b_evBoxOk 6 ⟨145, 146, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_47 :
    lm1CapSl3b_evBoxOk 6 ⟨146, 147, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_48 :
    lm1CapSl3b_evBoxOk 6 ⟨147, 148, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_49 :
    lm1CapSl3b_evBoxOk 6 ⟨74, 75, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_50 :
    lm1CapSl3b_evBoxOk 6 ⟨75, 76, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_51 :
    lm1CapSl3b_evBoxOk 6 ⟨76, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_52 :
    lm1CapSl3b_evBoxOk 6 ⟨77, 78, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_53 :
    lm1CapSl3b_evBoxOk 6 ⟨78, 79, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_54 :
    lm1CapSl3b_evBoxOk 6 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_55 :
    lm1CapSl3b_evBoxOk 6 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_56 :
    lm1CapSl3b_evBoxOk 6 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_57 :
    lm1CapSl3b_evBoxOk 6 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_58 :
    lm1CapSl3b_evBoxOk 6 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_59 :
    lm1CapSl3b_evBoxOk 6 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_60 :
    lm1CapSl3b_evBoxOk 6 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_61 :
    lm1CapSl3b_evBoxOk 6 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_62 :
    lm1CapSl3b_evBoxOk 6 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_63 :
    lm1CapSl3b_evBoxOk 6 ⟨44, 45, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_64 :
    lm1CapSl3b_evBoxOk 6 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_65 :
    lm1CapSl3b_evBoxOk 6 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_66 :
    lm1CapSl3b_evBoxOk 6 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_67 :
    lm1CapSl3b_evBoxOk 6 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_68 :
    lm1CapSl3b_evBoxOk 6 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_69 :
    lm1CapSl3b_evBoxOk 6 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_70 :
    lm1CapSl3b_evBoxOk 6 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_71 :
    lm1CapSl3b_evBoxOk 6 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_72 :
    lm1CapSl3b_evBoxOk 6 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_73 :
    lm1CapSl3b_evBoxOk 6 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_74 :
    lm1CapSl3b_evBoxOk 6 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_75 :
    lm1CapSl3b_evBoxOk 6 ⟨28, 29, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_76 :
    lm1CapSl3b_evBoxOk 6 ⟨29, 30, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_77 :
    lm1CapSl3b_evBoxOk 6 ⟨30, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_78 :
    lm1CapSl3b_evBoxOk 6 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_79 :
    lm1CapSl3b_evBoxOk 6 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_80 :
    lm1CapSl3b_evBoxOk 6 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_81 :
    lm1CapSl3b_evBoxOk 6 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_82 :
    lm1CapSl3b_evBoxOk 6 ⟨35, 36, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_83 :
    lm1CapSl3b_evBoxOk 6 ⟨36, 37, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_84 :
    lm1CapSl3b_evBoxOk 6 ⟨37, 38, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_85 :
    lm1CapSl3b_evBoxOk 6 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_86 :
    lm1CapSl3b_evBoxOk 6 ⟨39, 40, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_87 :
    lm1CapSl3b_evBoxOk 6 ⟨40, 41, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_88 :
    lm1CapSl3b_evBoxOk 6 ⟨41, 43, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_89 :
    lm1CapSl3b_evBoxOk 6 ⟨43, 45, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_90 :
    lm1CapSl3b_evBoxOk 6 ⟨45, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_91 :
    lm1CapSl3b_evBoxOk 6 ⟨47, 49, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_92 :
    lm1CapSl3b_evBoxOk 6 ⟨49, 51, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_93 :
    lm1CapSl3b_evBoxOk 6 ⟨51, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_94 :
    lm1CapSl3b_evBoxOk 6 ⟨53, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_95 :
    lm1CapSl3b_evBoxOk 6 ⟨55, 57, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_96 :
    lm1CapSl3b_evBoxOk 6 ⟨57, 59, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_97 :
    lm1CapSl3b_evBoxOk 6 ⟨59, 61, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_98 :
    lm1CapSl3b_evBoxOk 6 ⟨61, 63, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_99 :
    lm1CapSl3b_evBoxOk 6 ⟨63, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_100 :
    lm1CapSl3b_evBoxOk 6 ⟨65, 67, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_101 :
    lm1CapSl3b_evBoxOk 6 ⟨67, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_102 :
    lm1CapSl3b_evBoxOk 6 ⟨69, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_103 :
    lm1CapSl3b_evBoxOk 6 ⟨146, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_104 :
    lm1CapSl3b_evBoxOk 6 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      6 40 1
      85 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      6 40 1
      7 1 (lm1CapSl3b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_59 <|
  hr
private theorem lm1CapSl3b_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      6 40 1
      85 8 lm1CapSl3b_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_ev6_104 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl3b_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_m11 lm1CapSl3b_m12 lm1CapSl3b_m22
      lm1CapSl3b_m11Col lm1CapSl3b_m12Col lm1CapSl3b_m22Col
      lm1CapSl3b_hsI lm1CapSl3b_hσI lm1CapSl3b_heI
      6 40 1
      7 1 lm1CapSl3b_ev6_boxes = true :=
  lm1CapSl3b_ev6_ok_s0 <|
  lm1CapSl3b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
