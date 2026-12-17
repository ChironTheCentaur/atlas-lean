/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi09bCore

/-!
# Mixed Even Chunk 3 for `[0.508,0.5085]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4hi_09b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_09b_ev6_0 :
    m4hi_09b_evBoxOk 6 ⟨448, 449, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_1 :
    m4hi_09b_evBoxOk 6 ⟨449, 451, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_2 :
    m4hi_09b_evBoxOk 6 ⟨451, 453, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_3 :
    m4hi_09b_evBoxOk 6 ⟨453, 455, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_4 :
    m4hi_09b_evBoxOk 6 ⟨455, 457, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_5 :
    m4hi_09b_evBoxOk 6 ⟨457, 459, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_6 :
    m4hi_09b_evBoxOk 6 ⟨459, 460, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_7 :
    m4hi_09b_evBoxOk 6 ⟨460, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_8 :
    m4hi_09b_evBoxOk 6 ⟨461, 462, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_9 :
    m4hi_09b_evBoxOk 6 ⟨462, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_10 :
    m4hi_09b_evBoxOk 6 ⟨463, 464, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_11 :
    m4hi_09b_evBoxOk 6 ⟨464, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_12 :
    m4hi_09b_evBoxOk 6 ⟨465, 466, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_13 :
    m4hi_09b_evBoxOk 6 ⟨466, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_14 :
    m4hi_09b_evBoxOk 6 ⟨467, 468, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_15 :
    m4hi_09b_evBoxOk 6 ⟨468, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_16 :
    m4hi_09b_evBoxOk 6 ⟨469, 470, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_17 :
    m4hi_09b_evBoxOk 6 ⟨235, 236, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_18 :
    m4hi_09b_evBoxOk 6 ⟨236, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_19 :
    m4hi_09b_evBoxOk 6 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_20 :
    m4hi_09b_evBoxOk 6 ⟨238, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_21 :
    m4hi_09b_evBoxOk 6 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_22 :
    m4hi_09b_evBoxOk 6 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_23 :
    m4hi_09b_evBoxOk 6 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_24 :
    m4hi_09b_evBoxOk 6 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_25 :
    m4hi_09b_evBoxOk 6 ⟨243, 244, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_26 :
    m4hi_09b_evBoxOk 6 ⟨244, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_27 :
    m4hi_09b_evBoxOk 6 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_28 :
    m4hi_09b_evBoxOk 6 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_29 :
    m4hi_09b_evBoxOk 6 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_30 :
    m4hi_09b_evBoxOk 6 ⟨124, 125, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_31 :
    m4hi_09b_evBoxOk 6 ⟨125, 126, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_32 :
    m4hi_09b_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_33 :
    m4hi_09b_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_34 :
    m4hi_09b_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_35 :
    m4hi_09b_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_36 :
    m4hi_09b_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_37 :
    m4hi_09b_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_38 :
    m4hi_09b_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_39 :
    m4hi_09b_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_40 :
    m4hi_09b_evBoxOk 6 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_41 :
    m4hi_09b_evBoxOk 6 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_42 :
    m4hi_09b_evBoxOk 6 ⟨136, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_43 :
    m4hi_09b_evBoxOk 6 ⟨137, 138, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_44 :
    m4hi_09b_evBoxOk 6 ⟨138, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_45 :
    m4hi_09b_evBoxOk 6 ⟨139, 140, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_46 :
    m4hi_09b_evBoxOk 6 ⟨70, 71, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_47 :
    m4hi_09b_evBoxOk 6 ⟨71, 72, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_48 :
    m4hi_09b_evBoxOk 6 ⟨72, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_49 :
    m4hi_09b_evBoxOk 6 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_50 :
    m4hi_09b_evBoxOk 6 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_51 :
    m4hi_09b_evBoxOk 6 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_52 :
    m4hi_09b_evBoxOk 6 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_53 :
    m4hi_09b_evBoxOk 6 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_54 :
    m4hi_09b_evBoxOk 6 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_55 :
    m4hi_09b_evBoxOk 6 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_56 :
    m4hi_09b_evBoxOk 6 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_57 :
    m4hi_09b_evBoxOk 6 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_58 :
    m4hi_09b_evBoxOk 6 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_59 :
    m4hi_09b_evBoxOk 6 ⟨83, 85, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_60 :
    m4hi_09b_evBoxOk 6 ⟨85, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_61 :
    m4hi_09b_evBoxOk 6 ⟨87, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_62 :
    m4hi_09b_evBoxOk 6 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_63 :
    m4hi_09b_evBoxOk 6 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_64 :
    m4hi_09b_evBoxOk 6 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_65 :
    m4hi_09b_evBoxOk 6 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_66 :
    m4hi_09b_evBoxOk 6 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_67 :
    m4hi_09b_evBoxOk 6 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_68 :
    m4hi_09b_evBoxOk 6 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_69 :
    m4hi_09b_evBoxOk 6 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_70 :
    m4hi_09b_evBoxOk 6 ⟨105, 107, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_71 :
    m4hi_09b_evBoxOk 6 ⟨107, 109, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_72 :
    m4hi_09b_evBoxOk 6 ⟨109, 113, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_73 :
    m4hi_09b_evBoxOk 6 ⟨113, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_74 :
    m4hi_09b_evBoxOk 6 ⟨117, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_75 :
    m4hi_09b_evBoxOk 6 ⟨121, 125, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_76 :
    m4hi_09b_evBoxOk 6 ⟨125, 129, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_77 :
    m4hi_09b_evBoxOk 6 ⟨129, 133, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_78 :
    m4hi_09b_evBoxOk 6 ⟨133, 137, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_79 :
    m4hi_09b_evBoxOk 6 ⟨137, 141, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_80 :
    m4hi_09b_evBoxOk 6 ⟨141, 145, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_81 :
    m4hi_09b_evBoxOk 6 ⟨145, 149, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_82 :
    m4hi_09b_evBoxOk 6 ⟨149, 153, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_83 :
    m4hi_09b_evBoxOk 6 ⟨153, 157, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_84 :
    m4hi_09b_evBoxOk 6 ⟨157, 161, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_85 :
    m4hi_09b_evBoxOk 6 ⟨161, 165, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_86 :
    m4hi_09b_evBoxOk 6 ⟨165, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_87 :
    m4hi_09b_evBoxOk 6 ⟨169, 177, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_88 :
    m4hi_09b_evBoxOk 6 ⟨177, 185, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_89 :
    m4hi_09b_evBoxOk 6 ⟨185, 193, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_90 :
    m4hi_09b_evBoxOk 6 ⟨193, 201, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_91 :
    m4hi_09b_evBoxOk 6 ⟨201, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_92 :
    m4hi_09b_evBoxOk 6 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_93 :
    m4hi_09b_evBoxOk 6 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_94 :
    m4hi_09b_evBoxOk 6 ⟨225, 233, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_95 :
    m4hi_09b_evBoxOk 6 ⟨233, 241, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_96 :
    m4hi_09b_evBoxOk 6 ⟨241, 249, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_97 :
    m4hi_09b_evBoxOk 6 ⟨249, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_98 :
    m4hi_09b_evBoxOk 6 ⟨257, 265, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_99 :
    m4hi_09b_evBoxOk 6 ⟨265, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_100 :
    m4hi_09b_evBoxOk 6 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_101 :
    m4hi_09b_evBoxOk 6 ⟨281, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_102 :
    m4hi_09b_evBoxOk 6 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_103 :
    m4hi_09b_evBoxOk 6 ⟨297, 313, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_104 :
    m4hi_09b_evBoxOk 6 ⟨313, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      6 40 1
      85 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      6 40 1
      7 1 (m4hi_09b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_59 <|
  hr
private theorem m4hi_09b_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      6 40 1
      85 8 m4hi_09b_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev6_104 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_09b_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      6 40 1
      7 1 m4hi_09b_ev6_boxes = true :=
  m4hi_09b_ev6_ok_s0 <|
  m4hi_09b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
