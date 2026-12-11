/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od5_0 :
    hr2l_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_1 :
    hr2l_00_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_2 :
    hr2l_00_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_3 :
    hr2l_00_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_4 :
    hr2l_00_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_5 :
    hr2l_00_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_6 :
    hr2l_00_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_7 :
    hr2l_00_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_8 :
    hr2l_00_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_9 :
    hr2l_00_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_10 :
    hr2l_00_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_11 :
    hr2l_00_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_12 :
    hr2l_00_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_13 :
    hr2l_00_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_14 :
    hr2l_00_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_15 :
    hr2l_00_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_16 :
    hr2l_00_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_17 :
    hr2l_00_odBoxOk 5
      ⟨206, 207, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_18 :
    hr2l_00_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_19 :
    hr2l_00_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_20 :
    hr2l_00_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_21 :
    hr2l_00_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_22 :
    hr2l_00_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_23 :
    hr2l_00_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_24 :
    hr2l_00_odBoxOk 5
      ⟨421, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_25 :
    hr2l_00_odBoxOk 5
      ⟨423, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_26 :
    hr2l_00_odBoxOk 5
      ⟨425, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_27 :
    hr2l_00_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_28 :
    hr2l_00_odBoxOk 5
      ⟨429, 431, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_29 :
    hr2l_00_odBoxOk 5
      ⟨431, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_30 :
    hr2l_00_odBoxOk 5
      ⟨433, 435, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_31 :
    hr2l_00_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_32 :
    hr2l_00_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_33 :
    hr2l_00_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_34 :
    hr2l_00_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_35 :
    hr2l_00_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_36 :
    hr2l_00_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_37 :
    hr2l_00_odBoxOk 5
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_38 :
    hr2l_00_odBoxOk 5
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_39 :
    hr2l_00_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_40 :
    hr2l_00_odBoxOk 5
      ⟨222, 223, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_41 :
    hr2l_00_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_42 :
    hr2l_00_odBoxOk 5
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_43 :
    hr2l_00_odBoxOk 5
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_44 :
    hr2l_00_odBoxOk 5
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_45 :
    hr2l_00_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_46 :
    hr2l_00_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_47 :
    hr2l_00_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_48 :
    hr2l_00_odBoxOk 5
      ⟨115, 116, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_49 :
    hr2l_00_odBoxOk 5
      ⟨116, 117, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_50 :
    hr2l_00_odBoxOk 5
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_51 :
    hr2l_00_odBoxOk 5
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_52 :
    hr2l_00_odBoxOk 5
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_53 :
    hr2l_00_odBoxOk 5
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_54 :
    hr2l_00_odBoxOk 5
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_55 :
    hr2l_00_odBoxOk 5
      ⟨61, 62, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_56 :
    hr2l_00_odBoxOk 5
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_57 :
    hr2l_00_odBoxOk 5
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_58 :
    hr2l_00_odBoxOk 5
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_59 :
    hr2l_00_odBoxOk 5
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_60 :
    hr2l_00_odBoxOk 5
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_61 :
    hr2l_00_odBoxOk 5
      ⟨67, 68, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_62 :
    hr2l_00_odBoxOk 5
      ⟨34, 35, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_63 :
    hr2l_00_odBoxOk 5
      ⟨35, 36, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_64 :
    hr2l_00_odBoxOk 5
      ⟨36, 37, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_65 :
    hr2l_00_odBoxOk 5
      ⟨37, 38, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_66 :
    hr2l_00_odBoxOk 5
      ⟨38, 39, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_67 :
    hr2l_00_odBoxOk 5
      ⟨39, 40, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_68 :
    hr2l_00_odBoxOk 5
      ⟨40, 41, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_69 :
    hr2l_00_odBoxOk 5
      ⟨41, 42, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_70 :
    hr2l_00_odBoxOk 5
      ⟨21, 22, 2, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_71 :
    hr2l_00_odBoxOk 5
      ⟨22, 23, 2, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_72 :
    hr2l_00_odBoxOk 5
      ⟨23, 24, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_73 :
    hr2l_00_odBoxOk 5
      ⟨24, 25, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_74 :
    hr2l_00_odBoxOk 5
      ⟨25, 26, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_75 :
    hr2l_00_odBoxOk 5
      ⟨26, 27, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_76 :
    hr2l_00_odBoxOk 5
      ⟨27, 28, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_77 :
    hr2l_00_odBoxOk 5
      ⟨28, 29, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_78 :
    hr2l_00_odBoxOk 5
      ⟨29, 30, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_79 :
    hr2l_00_odBoxOk 5
      ⟨15, 16, 1, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_80 :
    hr2l_00_odBoxOk 5
      ⟨16, 17, 1, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_81 :
    hr2l_00_odBoxOk 5
      ⟨17, 18, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_82 :
    hr2l_00_odBoxOk 5
      ⟨18, 19, 1, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_83 :
    hr2l_00_odBoxOk 5
      ⟨19, 20, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_84 :
    hr2l_00_odBoxOk 5
      ⟨20, 21, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_85 :
    hr2l_00_odBoxOk 5
      ⟨21, 22, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_86 :
    hr2l_00_odBoxOk 5
      ⟨22, 23, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_87 :
    hr2l_00_odBoxOk 5
      ⟨23, 24, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_88 :
    hr2l_00_odBoxOk 5
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_89 :
    hr2l_00_odBoxOk 5
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_90 :
    hr2l_00_odBoxOk 5
      ⟨26, 28, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_91 :
    hr2l_00_odBoxOk 5
      ⟨28, 30, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_92 :
    hr2l_00_odBoxOk 5
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_93 :
    hr2l_00_odBoxOk 5
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_94 :
    hr2l_00_odBoxOk 5
      ⟨34, 36, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_95 :
    hr2l_00_odBoxOk 5
      ⟨36, 38, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_96 :
    hr2l_00_odBoxOk 5
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_97 :
    hr2l_00_odBoxOk 5
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_98 :
    hr2l_00_odBoxOk 5
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_99 :
    hr2l_00_odBoxOk 5
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_100 :
    hr2l_00_odBoxOk 5
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5
      48 1
      66 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5
      48 1
      6 1 (hr2l_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_59 <|
  hr
private theorem hr2l_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5
      48 1
      66 8 hr2l_00_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od5_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr2l_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 5
      48 1
      6 1 hr2l_00_od5_boxes = true :=
  hr2l_00_od5_ok_s0 <|
  hr2l_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
