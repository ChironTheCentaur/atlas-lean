/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 0 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od0_0 :
    hr1l_00_odBoxOk 0
      ⟨24, 25, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_1 :
    hr1l_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_2 :
    hr1l_00_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_3 :
    hr1l_00_odBoxOk 0
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_4 :
    hr1l_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_5 :
    hr1l_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_6 :
    hr1l_00_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_7 :
    hr1l_00_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_8 :
    hr1l_00_odBoxOk 0
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_9 :
    hr1l_00_odBoxOk 0
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_10 :
    hr1l_00_odBoxOk 0
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_11 :
    hr1l_00_odBoxOk 0
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_12 :
    hr1l_00_odBoxOk 0
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_13 :
    hr1l_00_odBoxOk 0
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_14 :
    hr1l_00_odBoxOk 0
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_15 :
    hr1l_00_odBoxOk 0
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_16 :
    hr1l_00_odBoxOk 0
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_17 :
    hr1l_00_odBoxOk 0
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_18 :
    hr1l_00_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_19 :
    hr1l_00_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_20 :
    hr1l_00_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_21 :
    hr1l_00_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_22 :
    hr1l_00_odBoxOk 0
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_23 :
    hr1l_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_24 :
    hr1l_00_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_25 :
    hr1l_00_odBoxOk 0
      ⟨49, 50, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_26 :
    hr1l_00_odBoxOk 0
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_27 :
    hr1l_00_odBoxOk 0
      ⟨101, 102, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_28 :
    hr1l_00_odBoxOk 0
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_29 :
    hr1l_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_30 :
    hr1l_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_31 :
    hr1l_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_32 :
    hr1l_00_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_33 :
    hr1l_00_odBoxOk 0
      ⟨107, 108, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_34 :
    hr1l_00_odBoxOk 0
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_35 :
    hr1l_00_odBoxOk 0
      ⟨109, 110, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_36 :
    hr1l_00_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_37 :
    hr1l_00_odBoxOk 0
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_38 :
    hr1l_00_odBoxOk 0
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_39 :
    hr1l_00_odBoxOk 0
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_40 :
    hr1l_00_odBoxOk 0
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_41 :
    hr1l_00_odBoxOk 0
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_42 :
    hr1l_00_odBoxOk 0
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_43 :
    hr1l_00_odBoxOk 0
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_44 :
    hr1l_00_odBoxOk 0
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_45 :
    hr1l_00_odBoxOk 0
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_46 :
    hr1l_00_odBoxOk 0
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_47 :
    hr1l_00_odBoxOk 0
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_48 :
    hr1l_00_odBoxOk 0
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_49 :
    hr1l_00_odBoxOk 0
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_50 :
    hr1l_00_odBoxOk 0
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_51 :
    hr1l_00_odBoxOk 0
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_52 :
    hr1l_00_odBoxOk 0
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_53 :
    hr1l_00_odBoxOk 0
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_54 :
    hr1l_00_odBoxOk 0
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_55 :
    hr1l_00_odBoxOk 0
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_56 :
    hr1l_00_odBoxOk 0
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_57 :
    hr1l_00_odBoxOk 0
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_58 :
    hr1l_00_odBoxOk 0
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_59 :
    hr1l_00_odBoxOk 0
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_60 :
    hr1l_00_odBoxOk 0
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_61 :
    hr1l_00_odBoxOk 0
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_62 :
    hr1l_00_odBoxOk 0
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_63 :
    hr1l_00_odBoxOk 0
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_64 :
    hr1l_00_odBoxOk 0
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_65 :
    hr1l_00_odBoxOk 0
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_66 :
    hr1l_00_odBoxOk 0
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_67 :
    hr1l_00_odBoxOk 0
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_68 :
    hr1l_00_odBoxOk 0
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_69 :
    hr1l_00_odBoxOk 0
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_70 :
    hr1l_00_odBoxOk 0
      ⟨73, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_71 :
    hr1l_00_odBoxOk 0
      ⟨75, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_72 :
    hr1l_00_odBoxOk 0
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_73 :
    hr1l_00_odBoxOk 0
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_74 :
    hr1l_00_odBoxOk 0
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_75 :
    hr1l_00_odBoxOk 0
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_76 :
    hr1l_00_odBoxOk 0
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_77 :
    hr1l_00_odBoxOk 0
      ⟨87, 89, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_78 :
    hr1l_00_odBoxOk 0
      ⟨89, 91, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_79 :
    hr1l_00_odBoxOk 0
      ⟨91, 93, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_80 :
    hr1l_00_odBoxOk 0
      ⟨93, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_81 :
    hr1l_00_odBoxOk 0
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_82 :
    hr1l_00_odBoxOk 0
      ⟨97, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_83 :
    hr1l_00_odBoxOk 0
      ⟨101, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_84 :
    hr1l_00_odBoxOk 0
      ⟨105, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_85 :
    hr1l_00_odBoxOk 0
      ⟨109, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_86 :
    hr1l_00_odBoxOk 0
      ⟨113, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_87 :
    hr1l_00_odBoxOk 0
      ⟨117, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_88 :
    hr1l_00_odBoxOk 0
      ⟨121, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_89 :
    hr1l_00_odBoxOk 0
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_90 :
    hr1l_00_odBoxOk 0
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_91 :
    hr1l_00_odBoxOk 0
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_92 :
    hr1l_00_odBoxOk 0
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_93 :
    hr1l_00_odBoxOk 0
      ⟨141, 149, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_94 :
    hr1l_00_odBoxOk 0
      ⟨149, 157, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_95 :
    hr1l_00_odBoxOk 0
      ⟨157, 165, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_96 :
    hr1l_00_odBoxOk 0
      ⟨165, 173, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_97 :
    hr1l_00_odBoxOk 0
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_98 :
    hr1l_00_odBoxOk 0
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_99 :
    hr1l_00_odBoxOk 0
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_100 :
    hr1l_00_odBoxOk 0
      ⟨197, 205, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_101 :
    hr1l_00_odBoxOk 0
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_102 :
    hr1l_00_odBoxOk 0
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_103 :
    hr1l_00_odBoxOk 0
      ⟨221, 237, 8, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_104 :
    hr1l_00_odBoxOk 0
      ⟨237, 253, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_105 :
    hr1l_00_odBoxOk 0
      ⟨253, 269, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_106 :
    hr1l_00_odBoxOk 0
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_107 :
    hr1l_00_odBoxOk 0
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_108 :
    hr1l_00_odBoxOk 0
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_109 :
    hr1l_00_odBoxOk 0
      ⟨317, 333, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_110 :
    hr1l_00_odBoxOk 0
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_111 :
    hr1l_00_odBoxOk 0
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_112 :
    hr1l_00_odBoxOk 0
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 0
      48 1
      126 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 0
      48 1
      3 1 (hr1l_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_59 <|
  hr
private theorem hr1l_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 0
      48 1
      126 16 hr1l_00_od0_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od0_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 0
      48 1
      3 1 hr1l_00_od0_boxes = true :=
  hr1l_00_od0_ok_s0 <|
  hr1l_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
