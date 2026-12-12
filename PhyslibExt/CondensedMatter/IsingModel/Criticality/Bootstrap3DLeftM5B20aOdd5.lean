/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B20aCore

/-!
# Mixed Odd Chunk 5 for `[0.5105,0.512]x[1.25,1.2525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m5b_20a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_20a_od5_0 :
    m5b_20a_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_1 :
    m5b_20a_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_2 :
    m5b_20a_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_3 :
    m5b_20a_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_4 :
    m5b_20a_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_5 :
    m5b_20a_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_6 :
    m5b_20a_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_7 :
    m5b_20a_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_8 :
    m5b_20a_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_9 :
    m5b_20a_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_10 :
    m5b_20a_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_11 :
    m5b_20a_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_12 :
    m5b_20a_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_13 :
    m5b_20a_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_14 :
    m5b_20a_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_15 :
    m5b_20a_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_16 :
    m5b_20a_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_17 :
    m5b_20a_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_18 :
    m5b_20a_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_19 :
    m5b_20a_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_20 :
    m5b_20a_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_21 :
    m5b_20a_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_22 :
    m5b_20a_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_23 :
    m5b_20a_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_24 :
    m5b_20a_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_25 :
    m5b_20a_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_26 :
    m5b_20a_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_27 :
    m5b_20a_odBoxOk 5
      ⟨216, 217, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_28 :
    m5b_20a_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_29 :
    m5b_20a_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_30 :
    m5b_20a_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_31 :
    m5b_20a_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_32 :
    m5b_20a_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_33 :
    m5b_20a_odBoxOk 5
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_34 :
    m5b_20a_odBoxOk 5
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_35 :
    m5b_20a_odBoxOk 5
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_36 :
    m5b_20a_odBoxOk 5
      ⟨225, 226, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_37 :
    m5b_20a_odBoxOk 5
      ⟨226, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_38 :
    m5b_20a_odBoxOk 5
      ⟨227, 228, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_39 :
    m5b_20a_odBoxOk 5
      ⟨114, 115, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_40 :
    m5b_20a_odBoxOk 5
      ⟨115, 116, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_41 :
    m5b_20a_odBoxOk 5
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_42 :
    m5b_20a_odBoxOk 5
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_43 :
    m5b_20a_odBoxOk 5
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_44 :
    m5b_20a_odBoxOk 5
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_45 :
    m5b_20a_odBoxOk 5
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_46 :
    m5b_20a_odBoxOk 5
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_47 :
    m5b_20a_odBoxOk 5
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_48 :
    m5b_20a_odBoxOk 5
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_49 :
    m5b_20a_odBoxOk 5
      ⟨62, 63, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_50 :
    m5b_20a_odBoxOk 5
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_51 :
    m5b_20a_odBoxOk 5
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_52 :
    m5b_20a_odBoxOk 5
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_53 :
    m5b_20a_odBoxOk 5
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_54 :
    m5b_20a_odBoxOk 5
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_55 :
    m5b_20a_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_56 :
    m5b_20a_odBoxOk 5
      ⟨69, 70, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_57 :
    m5b_20a_odBoxOk 5
      ⟨70, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_58 :
    m5b_20a_odBoxOk 5
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_59 :
    m5b_20a_odBoxOk 5
      ⟨36, 37, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_60 :
    m5b_20a_odBoxOk 5
      ⟨37, 38, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_61 :
    m5b_20a_odBoxOk 5
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_62 :
    m5b_20a_odBoxOk 5
      ⟨39, 40, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_63 :
    m5b_20a_odBoxOk 5
      ⟨40, 41, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_64 :
    m5b_20a_odBoxOk 5
      ⟨41, 42, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_65 :
    m5b_20a_odBoxOk 5
      ⟨42, 43, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_66 :
    m5b_20a_odBoxOk 5
      ⟨43, 44, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_67 :
    m5b_20a_odBoxOk 5
      ⟨44, 45, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_68 :
    m5b_20a_odBoxOk 5
      ⟨45, 46, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_69 :
    m5b_20a_odBoxOk 5
      ⟨23, 24, 2, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_70 :
    m5b_20a_odBoxOk 5
      ⟨24, 25, 2, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_71 :
    m5b_20a_odBoxOk 5
      ⟨25, 26, 2, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_72 :
    m5b_20a_odBoxOk 5
      ⟨26, 27, 2, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_73 :
    m5b_20a_odBoxOk 5
      ⟨27, 28, 2, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_74 :
    m5b_20a_odBoxOk 5
      ⟨28, 29, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_75 :
    m5b_20a_odBoxOk 5
      ⟨29, 30, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_76 :
    m5b_20a_odBoxOk 5
      ⟨30, 31, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_77 :
    m5b_20a_odBoxOk 5
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_78 :
    m5b_20a_odBoxOk 5
      ⟨32, 33, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_79 :
    m5b_20a_odBoxOk 5
      ⟨33, 34, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_80 :
    m5b_20a_odBoxOk 5
      ⟨17, 18, 1, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_81 :
    m5b_20a_odBoxOk 5
      ⟨18, 19, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_82 :
    m5b_20a_odBoxOk 5
      ⟨19, 20, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_83 :
    m5b_20a_odBoxOk 5
      ⟨20, 21, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_84 :
    m5b_20a_odBoxOk 5
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_85 :
    m5b_20a_odBoxOk 5
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_86 :
    m5b_20a_odBoxOk 5
      ⟨23, 24, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_87 :
    m5b_20a_odBoxOk 5
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_88 :
    m5b_20a_odBoxOk 5
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_89 :
    m5b_20a_odBoxOk 5
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_90 :
    m5b_20a_odBoxOk 5
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_91 :
    m5b_20a_odBoxOk 5
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_92 :
    m5b_20a_odBoxOk 5
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_93 :
    m5b_20a_odBoxOk 5
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_94 :
    m5b_20a_odBoxOk 5
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_95 :
    m5b_20a_odBoxOk 5
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_96 :
    m5b_20a_odBoxOk 5
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_97 :
    m5b_20a_odBoxOk 5
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_98 :
    m5b_20a_odBoxOk 5
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_99 :
    m5b_20a_odBoxOk 5
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_100 :
    m5b_20a_odBoxOk 5
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_20a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_20a_pPos m5b_20a_pNeg m5b_20a_pPosCol m5b_20a_pNegCol
      1021 1024 2500 2505 2000 5
      48 1
      37 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_20a_pPos m5b_20a_pNeg m5b_20a_pPosCol m5b_20a_pNegCol
      1021 1024 2500 2505 2000 5
      48 1
      6 1 (m5b_20a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_59 <|
  hr
private theorem m5b_20a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_20a_pPos m5b_20a_pNeg m5b_20a_pPosCol m5b_20a_pNegCol
      1021 1024 2500 2505 2000 5
      48 1
      37 4 m5b_20a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_20a_od5_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_20a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_20a_pPos m5b_20a_pNeg m5b_20a_pPosCol m5b_20a_pNegCol
      1021 1024 2500 2505 2000 5
      48 1
      6 1 m5b_20a_od5_boxes = true :=
  m5b_20a_od5_ok_s0 <|
  m5b_20a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
