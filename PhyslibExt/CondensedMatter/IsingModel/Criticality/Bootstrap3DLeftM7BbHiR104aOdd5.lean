/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR104aCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.3665,1.36725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7hr1_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_04a_od5_0 :
    m7hr1_04a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_1 :
    m7hr1_04a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_2 :
    m7hr1_04a_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_3 :
    m7hr1_04a_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_4 :
    m7hr1_04a_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_5 :
    m7hr1_04a_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_6 :
    m7hr1_04a_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_7 :
    m7hr1_04a_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_8 :
    m7hr1_04a_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_9 :
    m7hr1_04a_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_10 :
    m7hr1_04a_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_11 :
    m7hr1_04a_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_12 :
    m7hr1_04a_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_13 :
    m7hr1_04a_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_14 :
    m7hr1_04a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_15 :
    m7hr1_04a_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_16 :
    m7hr1_04a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_17 :
    m7hr1_04a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_18 :
    m7hr1_04a_odBoxOk 5
      ⟨206, 207, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_19 :
    m7hr1_04a_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_20 :
    m7hr1_04a_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_21 :
    m7hr1_04a_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_22 :
    m7hr1_04a_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_23 :
    m7hr1_04a_odBoxOk 5
      ⟨419, 421, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_24 :
    m7hr1_04a_odBoxOk 5
      ⟨421, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_25 :
    m7hr1_04a_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_26 :
    m7hr1_04a_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_27 :
    m7hr1_04a_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_28 :
    m7hr1_04a_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_29 :
    m7hr1_04a_odBoxOk 5
      ⟨431, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_30 :
    m7hr1_04a_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_31 :
    m7hr1_04a_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_32 :
    m7hr1_04a_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_33 :
    m7hr1_04a_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_34 :
    m7hr1_04a_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_35 :
    m7hr1_04a_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_36 :
    m7hr1_04a_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_37 :
    m7hr1_04a_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_38 :
    m7hr1_04a_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_39 :
    m7hr1_04a_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_40 :
    m7hr1_04a_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_41 :
    m7hr1_04a_odBoxOk 5
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_42 :
    m7hr1_04a_odBoxOk 5
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_43 :
    m7hr1_04a_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_44 :
    m7hr1_04a_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_45 :
    m7hr1_04a_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_46 :
    m7hr1_04a_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_47 :
    m7hr1_04a_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_48 :
    m7hr1_04a_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_49 :
    m7hr1_04a_odBoxOk 5
      ⟨226, 227, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_50 :
    m7hr1_04a_odBoxOk 5
      ⟨227, 228, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_51 :
    m7hr1_04a_odBoxOk 5
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_52 :
    m7hr1_04a_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_53 :
    m7hr1_04a_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_54 :
    m7hr1_04a_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_55 :
    m7hr1_04a_odBoxOk 5
      ⟨116, 117, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_56 :
    m7hr1_04a_odBoxOk 5
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_57 :
    m7hr1_04a_odBoxOk 5
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_58 :
    m7hr1_04a_odBoxOk 5
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_59 :
    m7hr1_04a_odBoxOk 5
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_60 :
    m7hr1_04a_odBoxOk 5
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_61 :
    m7hr1_04a_odBoxOk 5
      ⟨61, 62, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_62 :
    m7hr1_04a_odBoxOk 5
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_63 :
    m7hr1_04a_odBoxOk 5
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_64 :
    m7hr1_04a_odBoxOk 5
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_65 :
    m7hr1_04a_odBoxOk 5
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_66 :
    m7hr1_04a_odBoxOk 5
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_67 :
    m7hr1_04a_odBoxOk 5
      ⟨67, 68, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_68 :
    m7hr1_04a_odBoxOk 5
      ⟨34, 35, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_69 :
    m7hr1_04a_odBoxOk 5
      ⟨35, 36, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_70 :
    m7hr1_04a_odBoxOk 5
      ⟨36, 37, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_71 :
    m7hr1_04a_odBoxOk 5
      ⟨37, 38, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_72 :
    m7hr1_04a_odBoxOk 5
      ⟨38, 39, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_73 :
    m7hr1_04a_odBoxOk 5
      ⟨39, 40, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_74 :
    m7hr1_04a_odBoxOk 5
      ⟨40, 41, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_75 :
    m7hr1_04a_odBoxOk 5
      ⟨41, 42, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_76 :
    m7hr1_04a_odBoxOk 5
      ⟨21, 22, 2, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_77 :
    m7hr1_04a_odBoxOk 5
      ⟨22, 23, 2, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_78 :
    m7hr1_04a_odBoxOk 5
      ⟨23, 24, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_79 :
    m7hr1_04a_odBoxOk 5
      ⟨24, 25, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_80 :
    m7hr1_04a_odBoxOk 5
      ⟨25, 26, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_81 :
    m7hr1_04a_odBoxOk 5
      ⟨26, 27, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_82 :
    m7hr1_04a_odBoxOk 5
      ⟨27, 28, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_83 :
    m7hr1_04a_odBoxOk 5
      ⟨28, 29, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_84 :
    m7hr1_04a_odBoxOk 5
      ⟨29, 30, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_85 :
    m7hr1_04a_odBoxOk 5
      ⟨15, 16, 1, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_86 :
    m7hr1_04a_odBoxOk 5
      ⟨16, 17, 1, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_87 :
    m7hr1_04a_odBoxOk 5
      ⟨17, 18, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_88 :
    m7hr1_04a_odBoxOk 5
      ⟨18, 19, 1, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_89 :
    m7hr1_04a_odBoxOk 5
      ⟨19, 20, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_90 :
    m7hr1_04a_odBoxOk 5
      ⟨20, 21, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_91 :
    m7hr1_04a_odBoxOk 5
      ⟨21, 22, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_92 :
    m7hr1_04a_odBoxOk 5
      ⟨22, 23, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_93 :
    m7hr1_04a_odBoxOk 5
      ⟨23, 24, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_94 :
    m7hr1_04a_odBoxOk 5
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_95 :
    m7hr1_04a_odBoxOk 5
      ⟨25, 27, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_96 :
    m7hr1_04a_odBoxOk 5
      ⟨27, 29, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_97 :
    m7hr1_04a_odBoxOk 5
      ⟨29, 31, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_98 :
    m7hr1_04a_odBoxOk 5
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_99 :
    m7hr1_04a_odBoxOk 5
      ⟨33, 35, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_100 :
    m7hr1_04a_odBoxOk 5
      ⟨35, 37, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_101 :
    m7hr1_04a_odBoxOk 5
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_102 :
    m7hr1_04a_odBoxOk 5
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_103 :
    m7hr1_04a_odBoxOk 5
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_104 :
    m7hr1_04a_odBoxOk 5
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_105 :
    m7hr1_04a_odBoxOk 5
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_pPos m7hr1_04a_pNeg m7hr1_04a_pPosCol m7hr1_04a_pNegCol
      2057 2060 5466 5469 4000 5
      48 1
      121 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_pPos m7hr1_04a_pNeg m7hr1_04a_pPosCol m7hr1_04a_pNegCol
      2057 2060 5466 5469 4000 5
      48 1
      6 1 (m7hr1_04a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_59 <|
  hr
private theorem m7hr1_04a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_pPos m7hr1_04a_pNeg m7hr1_04a_pPosCol m7hr1_04a_pNegCol
      2057 2060 5466 5469 4000 5
      48 1
      121 16 m7hr1_04a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_od5_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_04a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_pPos m7hr1_04a_pNeg m7hr1_04a_pPosCol m7hr1_04a_pNegCol
      2057 2060 5466 5469 4000 5
      48 1
      6 1 m7hr1_04a_od5_boxes = true :=
  m7hr1_04a_od5_ok_s0 <|
  m7hr1_04a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
