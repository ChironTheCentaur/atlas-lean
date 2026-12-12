/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Odd Chunk 1 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_od2_0 :
    m4hi_11ba_odBoxOk 2
      ⟨24, 25, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_1 :
    m4hi_11ba_odBoxOk 2
      ⟨50, 51, 16, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_2 :
    m4hi_11ba_odBoxOk 2
      ⟨51, 52, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_3 :
    m4hi_11ba_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_4 :
    m4hi_11ba_odBoxOk 2
      ⟨106, 107, 32, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_5 :
    m4hi_11ba_odBoxOk 2
      ⟨107, 108, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_6 :
    m4hi_11ba_odBoxOk 2
      ⟨108, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_7 :
    m4hi_11ba_odBoxOk 2
      ⟨109, 110, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_8 :
    m4hi_11ba_odBoxOk 2
      ⟨110, 111, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_9 :
    m4hi_11ba_odBoxOk 2
      ⟨111, 112, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_10 :
    m4hi_11ba_odBoxOk 2
      ⟨112, 113, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_11 :
    m4hi_11ba_odBoxOk 2
      ⟨113, 114, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_12 :
    m4hi_11ba_odBoxOk 2
      ⟨114, 115, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_13 :
    m4hi_11ba_odBoxOk 2
      ⟨115, 116, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_14 :
    m4hi_11ba_odBoxOk 2
      ⟨116, 117, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_15 :
    m4hi_11ba_odBoxOk 2
      ⟨117, 118, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_16 :
    m4hi_11ba_odBoxOk 2
      ⟨59, 60, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_17 :
    m4hi_11ba_odBoxOk 2
      ⟨60, 61, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_18 :
    m4hi_11ba_odBoxOk 2
      ⟨61, 62, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_19 :
    m4hi_11ba_odBoxOk 2
      ⟨62, 63, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_20 :
    m4hi_11ba_odBoxOk 2
      ⟨63, 64, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_21 :
    m4hi_11ba_odBoxOk 2
      ⟨64, 65, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_22 :
    m4hi_11ba_odBoxOk 2
      ⟨65, 66, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_23 :
    m4hi_11ba_odBoxOk 2
      ⟨66, 67, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_24 :
    m4hi_11ba_odBoxOk 2
      ⟨134, 135, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_25 :
    m4hi_11ba_odBoxOk 2
      ⟨135, 136, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_26 :
    m4hi_11ba_odBoxOk 2
      ⟨136, 137, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_27 :
    m4hi_11ba_odBoxOk 2
      ⟨137, 138, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_28 :
    m4hi_11ba_odBoxOk 2
      ⟨138, 139, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_29 :
    m4hi_11ba_odBoxOk 2
      ⟨139, 140, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_30 :
    m4hi_11ba_odBoxOk 2
      ⟨140, 141, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_31 :
    m4hi_11ba_odBoxOk 2
      ⟨141, 142, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_32 :
    m4hi_11ba_odBoxOk 2
      ⟨142, 143, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_33 :
    m4hi_11ba_odBoxOk 2
      ⟨143, 144, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_34 :
    m4hi_11ba_odBoxOk 2
      ⟨144, 145, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_35 :
    m4hi_11ba_odBoxOk 2
      ⟨145, 146, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_36 :
    m4hi_11ba_odBoxOk 2
      ⟨146, 147, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_37 :
    m4hi_11ba_odBoxOk 2
      ⟨147, 148, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_38 :
    m4hi_11ba_odBoxOk 2
      ⟨148, 149, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_39 :
    m4hi_11ba_odBoxOk 2
      ⟨149, 150, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_40 :
    m4hi_11ba_odBoxOk 2
      ⟨150, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_41 :
    m4hi_11ba_odBoxOk 2
      ⟨151, 153, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_42 :
    m4hi_11ba_odBoxOk 2
      ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_43 :
    m4hi_11ba_odBoxOk 2
      ⟨155, 157, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_44 :
    m4hi_11ba_odBoxOk 2
      ⟨157, 159, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_45 :
    m4hi_11ba_odBoxOk 2
      ⟨159, 161, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_46 :
    m4hi_11ba_odBoxOk 2
      ⟨161, 163, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_47 :
    m4hi_11ba_odBoxOk 2
      ⟨163, 167, 32, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_48 :
    m4hi_11ba_odBoxOk 2
      ⟨167, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_49 :
    m4hi_11ba_odBoxOk 2
      ⟨171, 175, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_50 :
    m4hi_11ba_odBoxOk 2
      ⟨175, 179, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_51 :
    m4hi_11ba_odBoxOk 2
      ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_52 :
    m4hi_11ba_odBoxOk 2
      ⟨183, 187, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_53 :
    m4hi_11ba_odBoxOk 2
      ⟨187, 191, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_54 :
    m4hi_11ba_odBoxOk 2
      ⟨191, 195, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_55 :
    m4hi_11ba_odBoxOk 2
      ⟨195, 203, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_56 :
    m4hi_11ba_odBoxOk 2
      ⟨203, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_57 :
    m4hi_11ba_odBoxOk 2
      ⟨211, 219, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_58 :
    m4hi_11ba_odBoxOk 2
      ⟨219, 227, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_59 :
    m4hi_11ba_odBoxOk 2
      ⟨227, 235, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_60 :
    m4hi_11ba_odBoxOk 2
      ⟨235, 243, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_61 :
    m4hi_11ba_odBoxOk 2
      ⟨243, 251, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_62 :
    m4hi_11ba_odBoxOk 2
      ⟨251, 259, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_63 :
    m4hi_11ba_odBoxOk 2
      ⟨259, 267, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_64 :
    m4hi_11ba_odBoxOk 2
      ⟨267, 283, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_65 :
    m4hi_11ba_odBoxOk 2
      ⟨283, 299, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_66 :
    m4hi_11ba_odBoxOk 2
      ⟨299, 315, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_67 :
    m4hi_11ba_odBoxOk 2
      ⟨315, 331, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_68 :
    m4hi_11ba_odBoxOk 2
      ⟨331, 347, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_69 :
    m4hi_11ba_odBoxOk 2
      ⟨347, 363, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_70 :
    m4hi_11ba_odBoxOk 2
      ⟨363, 379, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_71 :
    m4hi_11ba_odBoxOk 2
      ⟨379, 395, 32, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_72 :
    m4hi_11ba_odBoxOk 2
      ⟨395, 427, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_73 :
    m4hi_11ba_odBoxOk 2
      ⟨427, 459, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_74 :
    m4hi_11ba_odBoxOk 2
      ⟨459, 491, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_75 :
    m4hi_11ba_odBoxOk 2
      ⟨491, 523, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_76 :
    m4hi_11ba_odBoxOk 2
      ⟨523, 555, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_77 :
    m4hi_11ba_odBoxOk 2
      ⟨555, 587, 32, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_78 :
    m4hi_11ba_odBoxOk 2
      ⟨587, 619, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_79 :
    m4hi_11ba_odBoxOk 2
      ⟨619, 651, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_80 :
    m4hi_11ba_odBoxOk 2
      ⟨651, 683, 32, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_81 :
    m4hi_11ba_odBoxOk 2
      ⟨683, 747, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_82 :
    m4hi_11ba_odBoxOk 2
      ⟨747, 811, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_83 :
    m4hi_11ba_odBoxOk 2
      ⟨811, 875, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_84 :
    m4hi_11ba_odBoxOk 2
      ⟨875, 939, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_85 :
    m4hi_11ba_odBoxOk 2
      ⟨939, 1003, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_86 :
    m4hi_11ba_odBoxOk 2
      ⟨1003, 1067, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_87 :
    m4hi_11ba_odBoxOk 2
      ⟨1067, 1131, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_88 :
    m4hi_11ba_odBoxOk 2
      ⟨1131, 1195, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_89 :
    m4hi_11ba_odBoxOk 2
      ⟨1195, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 2
      40 1
      235 32 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 2
      40 1
      3 1 (m4hi_11ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_59 <|
  hr
private theorem m4hi_11ba_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 2
      40 1
      235 32 m4hi_11ba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od2_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m4hi_11ba_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 2
      40 1
      3 1 m4hi_11ba_od2_boxes = true :=
  m4hi_11ba_od2_ok_s0 <|
  m4hi_11ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
