/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00aaCore

/-!
# Mixed Odd Chunk 6 for `[0.5135,0.51425]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbco_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aa_od6_0 :
    m7bbco_00aa_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_1 :
    m7bbco_00aa_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_2 :
    m7bbco_00aa_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_3 :
    m7bbco_00aa_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_4 :
    m7bbco_00aa_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_5 :
    m7bbco_00aa_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_6 :
    m7bbco_00aa_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_7 :
    m7bbco_00aa_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_8 :
    m7bbco_00aa_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_9 :
    m7bbco_00aa_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_10 :
    m7bbco_00aa_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_11 :
    m7bbco_00aa_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_12 :
    m7bbco_00aa_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_13 :
    m7bbco_00aa_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_14 :
    m7bbco_00aa_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_15 :
    m7bbco_00aa_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_16 :
    m7bbco_00aa_odBoxOk 6
      ⟨247, 248, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_17 :
    m7bbco_00aa_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_18 :
    m7bbco_00aa_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_19 :
    m7bbco_00aa_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_20 :
    m7bbco_00aa_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_21 :
    m7bbco_00aa_odBoxOk 6
      ⟨126, 127, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_22 :
    m7bbco_00aa_odBoxOk 6
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_23 :
    m7bbco_00aa_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_24 :
    m7bbco_00aa_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_25 :
    m7bbco_00aa_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_26 :
    m7bbco_00aa_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_27 :
    m7bbco_00aa_odBoxOk 6
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_28 :
    m7bbco_00aa_odBoxOk 6
      ⟨133, 135, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_29 :
    m7bbco_00aa_odBoxOk 6
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_30 :
    m7bbco_00aa_odBoxOk 6
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_31 :
    m7bbco_00aa_odBoxOk 6
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_32 :
    m7bbco_00aa_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_33 :
    m7bbco_00aa_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_34 :
    m7bbco_00aa_odBoxOk 6
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_35 :
    m7bbco_00aa_odBoxOk 6
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_36 :
    m7bbco_00aa_odBoxOk 6
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_37 :
    m7bbco_00aa_odBoxOk 6
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_38 :
    m7bbco_00aa_odBoxOk 6
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_39 :
    m7bbco_00aa_odBoxOk 6
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_40 :
    m7bbco_00aa_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_41 :
    m7bbco_00aa_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_42 :
    m7bbco_00aa_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_43 :
    m7bbco_00aa_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_44 :
    m7bbco_00aa_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_45 :
    m7bbco_00aa_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_46 :
    m7bbco_00aa_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_47 :
    m7bbco_00aa_odBoxOk 6
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_48 :
    m7bbco_00aa_odBoxOk 6
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_49 :
    m7bbco_00aa_odBoxOk 6
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_50 :
    m7bbco_00aa_odBoxOk 6
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_51 :
    m7bbco_00aa_odBoxOk 6
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_52 :
    m7bbco_00aa_odBoxOk 6
      ⟨181, 183, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_53 :
    m7bbco_00aa_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_54 :
    m7bbco_00aa_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_55 :
    m7bbco_00aa_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_56 :
    m7bbco_00aa_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_57 :
    m7bbco_00aa_odBoxOk 6
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_58 :
    m7bbco_00aa_odBoxOk 6
      ⟨188, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_59 :
    m7bbco_00aa_odBoxOk 6
      ⟨189, 190, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_60 :
    m7bbco_00aa_odBoxOk 6
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_61 :
    m7bbco_00aa_odBoxOk 6
      ⟨191, 192, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_62 :
    m7bbco_00aa_odBoxOk 6
      ⟨192, 193, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_63 :
    m7bbco_00aa_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_64 :
    m7bbco_00aa_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_65 :
    m7bbco_00aa_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_66 :
    m7bbco_00aa_odBoxOk 6
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_67 :
    m7bbco_00aa_odBoxOk 6
      ⟨197, 199, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_68 :
    m7bbco_00aa_odBoxOk 6
      ⟨199, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_69 :
    m7bbco_00aa_odBoxOk 6
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_70 :
    m7bbco_00aa_odBoxOk 6
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_71 :
    m7bbco_00aa_odBoxOk 6
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_72 :
    m7bbco_00aa_odBoxOk 6
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_73 :
    m7bbco_00aa_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_74 :
    m7bbco_00aa_odBoxOk 6
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_75 :
    m7bbco_00aa_odBoxOk 6
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_76 :
    m7bbco_00aa_odBoxOk 6
      ⟨215, 219, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_77 :
    m7bbco_00aa_odBoxOk 6
      ⟨219, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_78 :
    m7bbco_00aa_odBoxOk 6
      ⟨223, 227, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_79 :
    m7bbco_00aa_odBoxOk 6
      ⟨227, 231, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_80 :
    m7bbco_00aa_odBoxOk 6
      ⟨231, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_81 :
    m7bbco_00aa_odBoxOk 6
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_82 :
    m7bbco_00aa_odBoxOk 6
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_83 :
    m7bbco_00aa_odBoxOk 6
      ⟨243, 247, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_84 :
    m7bbco_00aa_odBoxOk 6
      ⟨247, 251, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_85 :
    m7bbco_00aa_odBoxOk 6
      ⟨251, 259, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_86 :
    m7bbco_00aa_odBoxOk 6
      ⟨259, 267, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_87 :
    m7bbco_00aa_odBoxOk 6
      ⟨267, 275, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_88 :
    m7bbco_00aa_odBoxOk 6
      ⟨275, 283, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_89 :
    m7bbco_00aa_odBoxOk 6
      ⟨283, 291, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_90 :
    m7bbco_00aa_odBoxOk 6
      ⟨291, 299, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_91 :
    m7bbco_00aa_odBoxOk 6
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_92 :
    m7bbco_00aa_odBoxOk 6
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_93 :
    m7bbco_00aa_odBoxOk 6
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_94 :
    m7bbco_00aa_odBoxOk 6
      ⟨323, 339, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_95 :
    m7bbco_00aa_odBoxOk 6
      ⟨339, 355, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_96 :
    m7bbco_00aa_odBoxOk 6
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_97 :
    m7bbco_00aa_odBoxOk 6
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_98 :
    m7bbco_00aa_odBoxOk 6
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_99 :
    m7bbco_00aa_odBoxOk 6
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_100 :
    m7bbco_00aa_odBoxOk 6
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_101 :
    m7bbco_00aa_odBoxOk 6
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_102 :
    m7bbco_00aa_odBoxOk 6
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_103 :
    m7bbco_00aa_odBoxOk 6
      ⟨467, 499, 16, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_104 :
    m7bbco_00aa_odBoxOk 6
      ⟨499, 531, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_105 :
    m7bbco_00aa_odBoxOk 6
      ⟨531, 563, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_106 :
    m7bbco_00aa_odBoxOk 6
      ⟨563, 595, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_107 :
    m7bbco_00aa_odBoxOk 6
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_108 :
    m7bbco_00aa_odBoxOk 6
      ⟨627, 659, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_109 :
    m7bbco_00aa_odBoxOk 6
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_110 :
    m7bbco_00aa_odBoxOk 6
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_111 :
    m7bbco_00aa_odBoxOk 6
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 6
      48 1
      190 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 6
      48 1
      7 1 (m7bbco_00aa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_59 <|
  hr
private theorem m7bbco_00aa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 6
      48 1
      190 16 m7bbco_00aa_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od6_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 6
      48 1
      7 1 m7bbco_00aa_od6_boxes = true :=
  m7bbco_00aa_od6_ok_s0 <|
  m7bbco_00aa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
