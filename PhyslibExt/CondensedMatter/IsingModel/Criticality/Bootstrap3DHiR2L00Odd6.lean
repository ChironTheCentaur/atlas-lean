/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od6_0 :
    hr2l_00_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_1 :
    hr2l_00_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_2 :
    hr2l_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_3 :
    hr2l_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_4 :
    hr2l_00_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_5 :
    hr2l_00_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_6 :
    hr2l_00_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_7 :
    hr2l_00_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_8 :
    hr2l_00_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_9 :
    hr2l_00_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_10 :
    hr2l_00_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_11 :
    hr2l_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_12 :
    hr2l_00_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_13 :
    hr2l_00_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_14 :
    hr2l_00_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_15 :
    hr2l_00_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_16 :
    hr2l_00_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_17 :
    hr2l_00_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_18 :
    hr2l_00_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_19 :
    hr2l_00_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_20 :
    hr2l_00_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_21 :
    hr2l_00_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_22 :
    hr2l_00_odBoxOk 6
      ⟨252, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_23 :
    hr2l_00_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_24 :
    hr2l_00_odBoxOk 6
      ⟨127, 128, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_25 :
    hr2l_00_odBoxOk 6
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_26 :
    hr2l_00_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_27 :
    hr2l_00_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_28 :
    hr2l_00_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_29 :
    hr2l_00_odBoxOk 6
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_30 :
    hr2l_00_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_31 :
    hr2l_00_odBoxOk 6
      ⟨67, 68, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_32 :
    hr2l_00_odBoxOk 6
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_33 :
    hr2l_00_odBoxOk 6
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_34 :
    hr2l_00_odBoxOk 6
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_35 :
    hr2l_00_odBoxOk 6
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_36 :
    hr2l_00_odBoxOk 6
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_37 :
    hr2l_00_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_38 :
    hr2l_00_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_39 :
    hr2l_00_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_40 :
    hr2l_00_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_41 :
    hr2l_00_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_42 :
    hr2l_00_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_43 :
    hr2l_00_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_44 :
    hr2l_00_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_45 :
    hr2l_00_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_46 :
    hr2l_00_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_47 :
    hr2l_00_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_48 :
    hr2l_00_odBoxOk 6
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_49 :
    hr2l_00_odBoxOk 6
      ⟨85, 86, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_50 :
    hr2l_00_odBoxOk 6
      ⟨86, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_51 :
    hr2l_00_odBoxOk 6
      ⟨87, 88, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_52 :
    hr2l_00_odBoxOk 6
      ⟨88, 89, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_53 :
    hr2l_00_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_54 :
    hr2l_00_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_55 :
    hr2l_00_odBoxOk 6
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_56 :
    hr2l_00_odBoxOk 6
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_57 :
    hr2l_00_odBoxOk 6
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_58 :
    hr2l_00_odBoxOk 6
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_59 :
    hr2l_00_odBoxOk 6
      ⟨184, 185, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_60 :
    hr2l_00_odBoxOk 6
      ⟨185, 186, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_61 :
    hr2l_00_odBoxOk 6
      ⟨186, 187, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_62 :
    hr2l_00_odBoxOk 6
      ⟨187, 188, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_63 :
    hr2l_00_odBoxOk 6
      ⟨188, 189, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_64 :
    hr2l_00_odBoxOk 6
      ⟨189, 190, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_65 :
    hr2l_00_odBoxOk 6
      ⟨190, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_66 :
    hr2l_00_odBoxOk 6
      ⟨191, 192, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_67 :
    hr2l_00_odBoxOk 6
      ⟨192, 193, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_68 :
    hr2l_00_odBoxOk 6
      ⟨193, 194, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_69 :
    hr2l_00_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_70 :
    hr2l_00_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_71 :
    hr2l_00_odBoxOk 6
      ⟨98, 99, 8, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_72 :
    hr2l_00_odBoxOk 6
      ⟨99, 100, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_73 :
    hr2l_00_odBoxOk 6
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_74 :
    hr2l_00_odBoxOk 6
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_75 :
    hr2l_00_odBoxOk 6
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_76 :
    hr2l_00_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_77 :
    hr2l_00_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_78 :
    hr2l_00_odBoxOk 6
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_79 :
    hr2l_00_odBoxOk 6
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_80 :
    hr2l_00_odBoxOk 6
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_81 :
    hr2l_00_odBoxOk 6
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_82 :
    hr2l_00_odBoxOk 6
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_83 :
    hr2l_00_odBoxOk 6
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_84 :
    hr2l_00_odBoxOk 6
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_85 :
    hr2l_00_odBoxOk 6
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_86 :
    hr2l_00_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_87 :
    hr2l_00_odBoxOk 6
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_88 :
    hr2l_00_odBoxOk 6
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_89 :
    hr2l_00_odBoxOk 6
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_90 :
    hr2l_00_odBoxOk 6
      ⟨67, 69, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_91 :
    hr2l_00_odBoxOk 6
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_92 :
    hr2l_00_odBoxOk 6
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_93 :
    hr2l_00_odBoxOk 6
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_94 :
    hr2l_00_odBoxOk 6
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_95 :
    hr2l_00_odBoxOk 6
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_96 :
    hr2l_00_odBoxOk 6
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_97 :
    hr2l_00_odBoxOk 6
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_98 :
    hr2l_00_odBoxOk 6
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_99 :
    hr2l_00_odBoxOk 6
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_100 :
    hr2l_00_odBoxOk 6
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_101 :
    hr2l_00_odBoxOk 6
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_102 :
    hr2l_00_odBoxOk 6
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_103 :
    hr2l_00_odBoxOk 6
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_104 :
    hr2l_00_odBoxOk 6
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_105 :
    hr2l_00_odBoxOk 6
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_106 :
    hr2l_00_odBoxOk 6
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_107 :
    hr2l_00_odBoxOk 6
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_108 :
    hr2l_00_odBoxOk 6
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_109 :
    hr2l_00_odBoxOk 6
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_110 :
    hr2l_00_odBoxOk 6
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_111 :
    hr2l_00_odBoxOk 6
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_112 :
    hr2l_00_odBoxOk 6
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 6
      48 1
      185 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 6
      48 1
      7 1 (hr2l_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_59 <|
  hr
private theorem hr2l_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 6
      48 1
      185 16 hr2l_00_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od6_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr2l_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 6
      48 1
      7 1 hr2l_00_od6_boxes = true :=
  hr2l_00_od6_ok_s0 <|
  hr2l_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
