/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17bbCore

/-!
# Mixed Odd Chunk 1 for `[0.5105,0.512]x[1.2375,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5a_17bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17bb_od2_0 :
    m5a_17bb_odBoxOk 2
      ⟨24, 25, 8, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_1 :
    m5a_17bb_odBoxOk 2
      ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_2 :
    m5a_17bb_odBoxOk 2
      ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_3 :
    m5a_17bb_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_4 :
    m5a_17bb_odBoxOk 2
      ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_5 :
    m5a_17bb_odBoxOk 2
      ⟨107, 108, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_6 :
    m5a_17bb_odBoxOk 2
      ⟨216, 217, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_7 :
    m5a_17bb_odBoxOk 2
      ⟨217, 218, 64, 37, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_8 :
    m5a_17bb_odBoxOk 2
      ⟨218, 219, 64, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_9 :
    m5a_17bb_odBoxOk 2
      ⟨219, 220, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_10 :
    m5a_17bb_odBoxOk 2
      ⟨110, 111, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_11 :
    m5a_17bb_odBoxOk 2
      ⟨111, 112, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_12 :
    m5a_17bb_odBoxOk 2
      ⟨112, 113, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_13 :
    m5a_17bb_odBoxOk 2
      ⟨113, 114, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_14 :
    m5a_17bb_odBoxOk 2
      ⟨114, 115, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_15 :
    m5a_17bb_odBoxOk 2
      ⟨115, 116, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_16 :
    m5a_17bb_odBoxOk 2
      ⟨58, 59, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_17 :
    m5a_17bb_odBoxOk 2
      ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_18 :
    m5a_17bb_odBoxOk 2
      ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_19 :
    m5a_17bb_odBoxOk 2
      ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_20 :
    m5a_17bb_odBoxOk 2
      ⟨62, 63, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_21 :
    m5a_17bb_odBoxOk 2
      ⟨63, 64, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_22 :
    m5a_17bb_odBoxOk 2
      ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_23 :
    m5a_17bb_odBoxOk 2
      ⟨65, 66, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_24 :
    m5a_17bb_odBoxOk 2
      ⟨66, 67, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_25 :
    m5a_17bb_odBoxOk 2
      ⟨67, 68, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_26 :
    m5a_17bb_odBoxOk 2
      ⟨68, 69, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_27 :
    m5a_17bb_odBoxOk 2
      ⟨69, 70, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_28 :
    m5a_17bb_odBoxOk 2
      ⟨70, 71, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_29 :
    m5a_17bb_odBoxOk 2
      ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_30 :
    m5a_17bb_odBoxOk 2
      ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_31 :
    m5a_17bb_odBoxOk 2
      ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_32 :
    m5a_17bb_odBoxOk 2
      ⟨74, 75, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_33 :
    m5a_17bb_odBoxOk 2
      ⟨150, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_34 :
    m5a_17bb_odBoxOk 2
      ⟨151, 152, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_35 :
    m5a_17bb_odBoxOk 2
      ⟨152, 153, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_36 :
    m5a_17bb_odBoxOk 2
      ⟨153, 154, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_37 :
    m5a_17bb_odBoxOk 2
      ⟨308, 309, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_38 :
    m5a_17bb_odBoxOk 2
      ⟨309, 310, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_39 :
    m5a_17bb_odBoxOk 2
      ⟨310, 311, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_40 :
    m5a_17bb_odBoxOk 2
      ⟨311, 312, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_41 :
    m5a_17bb_odBoxOk 2
      ⟨312, 313, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_42 :
    m5a_17bb_odBoxOk 2
      ⟨313, 314, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_43 :
    m5a_17bb_odBoxOk 2
      ⟨314, 315, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_44 :
    m5a_17bb_odBoxOk 2
      ⟨315, 317, 64, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_45 :
    m5a_17bb_odBoxOk 2
      ⟨317, 319, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_46 :
    m5a_17bb_odBoxOk 2
      ⟨319, 321, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_47 :
    m5a_17bb_odBoxOk 2
      ⟨321, 323, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_48 :
    m5a_17bb_odBoxOk 2
      ⟨323, 327, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_49 :
    m5a_17bb_odBoxOk 2
      ⟨327, 331, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_50 :
    m5a_17bb_odBoxOk 2
      ⟨331, 335, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_51 :
    m5a_17bb_odBoxOk 2
      ⟨335, 339, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_52 :
    m5a_17bb_odBoxOk 2
      ⟨339, 347, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_53 :
    m5a_17bb_odBoxOk 2
      ⟨347, 355, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_54 :
    m5a_17bb_odBoxOk 2
      ⟨355, 363, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_55 :
    m5a_17bb_odBoxOk 2
      ⟨363, 371, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_56 :
    m5a_17bb_odBoxOk 2
      ⟨371, 379, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_57 :
    m5a_17bb_odBoxOk 2
      ⟨379, 395, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_58 :
    m5a_17bb_odBoxOk 2
      ⟨395, 411, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_59 :
    m5a_17bb_odBoxOk 2
      ⟨411, 427, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_60 :
    m5a_17bb_odBoxOk 2
      ⟨427, 443, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_61 :
    m5a_17bb_odBoxOk 2
      ⟨443, 459, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_62 :
    m5a_17bb_odBoxOk 2
      ⟨459, 475, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_63 :
    m5a_17bb_odBoxOk 2
      ⟨475, 491, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_64 :
    m5a_17bb_odBoxOk 2
      ⟨491, 523, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_65 :
    m5a_17bb_odBoxOk 2
      ⟨523, 555, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_66 :
    m5a_17bb_odBoxOk 2
      ⟨555, 587, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_67 :
    m5a_17bb_odBoxOk 2
      ⟨587, 619, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_68 :
    m5a_17bb_odBoxOk 2
      ⟨619, 651, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_69 :
    m5a_17bb_odBoxOk 2
      ⟨651, 683, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_70 :
    m5a_17bb_odBoxOk 2
      ⟨683, 715, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_71 :
    m5a_17bb_odBoxOk 2
      ⟨715, 747, 64, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_72 :
    m5a_17bb_odBoxOk 2
      ⟨747, 811, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_73 :
    m5a_17bb_odBoxOk 2
      ⟨811, 875, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_74 :
    m5a_17bb_odBoxOk 2
      ⟨875, 939, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_75 :
    m5a_17bb_odBoxOk 2
      ⟨939, 1003, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_76 :
    m5a_17bb_odBoxOk 2
      ⟨1003, 1067, 64, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_77 :
    m5a_17bb_odBoxOk 2
      ⟨1067, 1131, 64, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_78 :
    m5a_17bb_odBoxOk 2
      ⟨1131, 1195, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_79 :
    m5a_17bb_odBoxOk 2
      ⟨1195, 1259, 64, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_80 :
    m5a_17bb_odBoxOk 2
      ⟨1259, 1387, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_81 :
    m5a_17bb_odBoxOk 2
      ⟨1387, 1515, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_82 :
    m5a_17bb_odBoxOk 2
      ⟨1515, 1643, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_83 :
    m5a_17bb_odBoxOk 2
      ⟨1643, 1771, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_84 :
    m5a_17bb_odBoxOk 2
      ⟨1771, 1899, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_85 :
    m5a_17bb_odBoxOk 2
      ⟨1899, 2027, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_86 :
    m5a_17bb_odBoxOk 2
      ⟨2027, 2155, 64, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_87 :
    m5a_17bb_odBoxOk 2
      ⟨2155, 2283, 64, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_88 :
    m5a_17bb_odBoxOk 2
      ⟨2283, 2411, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_89 :
    m5a_17bb_odBoxOk 2
      ⟨2411, 2560, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_pPos m5a_17bb_pNeg m5a_17bb_pPosCol m5a_17bb_pNegCol
      1021 1024 2475 2480 2000 2
      40 1
      427 64 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_pPos m5a_17bb_pNeg m5a_17bb_pPosCol m5a_17bb_pNegCol
      1021 1024 2475 2480 2000 2
      40 1
      3 1 (m5a_17bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_59 <|
  hr
private theorem m5a_17bb_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_pPos m5a_17bb_pNeg m5a_17bb_pPosCol m5a_17bb_pNegCol
      1021 1024 2475 2480 2000 2
      40 1
      427 64 m5a_17bb_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od2_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5a_17bb_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_pPos m5a_17bb_pNeg m5a_17bb_pPosCol m5a_17bb_pNegCol
      1021 1024 2475 2480 2000 2
      40 1
      3 1 m5a_17bb_od2_boxes = true :=
  m5a_17bb_od2_ok_s0 <|
  m5a_17bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
