/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t10_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04bbaa_od3_0 :
    m9t10_04bbaa_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_1 :
    m9t10_04bbaa_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_2 :
    m9t10_04bbaa_odBoxOk 3
      ⟨259, 263, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_3 :
    m9t10_04bbaa_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_4 :
    m9t10_04bbaa_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_5 :
    m9t10_04bbaa_odBoxOk 3
      ⟨271, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_6 :
    m9t10_04bbaa_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_7 :
    m9t10_04bbaa_odBoxOk 3
      ⟨279, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_8 :
    m9t10_04bbaa_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_9 :
    m9t10_04bbaa_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_10 :
    m9t10_04bbaa_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_11 :
    m9t10_04bbaa_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_12 :
    m9t10_04bbaa_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_13 :
    m9t10_04bbaa_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_14 :
    m9t10_04bbaa_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_15 :
    m9t10_04bbaa_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_16 :
    m9t10_04bbaa_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_17 :
    m9t10_04bbaa_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_18 :
    m9t10_04bbaa_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_19 :
    m9t10_04bbaa_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_20 :
    m9t10_04bbaa_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_21 :
    m9t10_04bbaa_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_22 :
    m9t10_04bbaa_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_23 :
    m9t10_04bbaa_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_24 :
    m9t10_04bbaa_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_25 :
    m9t10_04bbaa_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_26 :
    m9t10_04bbaa_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_27 :
    m9t10_04bbaa_odBoxOk 3
      ⟨305, 306, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_28 :
    m9t10_04bbaa_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_29 :
    m9t10_04bbaa_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_30 :
    m9t10_04bbaa_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_31 :
    m9t10_04bbaa_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_32 :
    m9t10_04bbaa_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_33 :
    m9t10_04bbaa_odBoxOk 3
      ⟨79, 80, 16, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_34 :
    m9t10_04bbaa_odBoxOk 3
      ⟨80, 81, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_35 :
    m9t10_04bbaa_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_36 :
    m9t10_04bbaa_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_37 :
    m9t10_04bbaa_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_38 :
    m9t10_04bbaa_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_39 :
    m9t10_04bbaa_odBoxOk 3
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_40 :
    m9t10_04bbaa_odBoxOk 3
      ⟨43, 44, 8, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_41 :
    m9t10_04bbaa_odBoxOk 3
      ⟨44, 45, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_42 :
    m9t10_04bbaa_odBoxOk 3
      ⟨45, 46, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_43 :
    m9t10_04bbaa_odBoxOk 3
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_44 :
    m9t10_04bbaa_odBoxOk 3
      ⟨47, 48, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_45 :
    m9t10_04bbaa_odBoxOk 3
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_46 :
    m9t10_04bbaa_odBoxOk 3
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_47 :
    m9t10_04bbaa_odBoxOk 3
      ⟨50, 51, 8, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_48 :
    m9t10_04bbaa_odBoxOk 3
      ⟨51, 52, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_49 :
    m9t10_04bbaa_odBoxOk 3
      ⟨52, 53, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_50 :
    m9t10_04bbaa_odBoxOk 3
      ⟨53, 54, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_51 :
    m9t10_04bbaa_odBoxOk 3
      ⟨27, 28, 4, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_52 :
    m9t10_04bbaa_odBoxOk 3
      ⟨28, 29, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_53 :
    m9t10_04bbaa_odBoxOk 3
      ⟨29, 30, 4, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_54 :
    m9t10_04bbaa_odBoxOk 3
      ⟨30, 31, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_55 :
    m9t10_04bbaa_odBoxOk 3
      ⟨31, 32, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_56 :
    m9t10_04bbaa_odBoxOk 3
      ⟨32, 33, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_57 :
    m9t10_04bbaa_odBoxOk 3
      ⟨33, 34, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_58 :
    m9t10_04bbaa_odBoxOk 3
      ⟨34, 35, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_59 :
    m9t10_04bbaa_odBoxOk 3
      ⟨35, 36, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_60 :
    m9t10_04bbaa_odBoxOk 3
      ⟨36, 37, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_61 :
    m9t10_04bbaa_odBoxOk 3
      ⟨37, 38, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_62 :
    m9t10_04bbaa_odBoxOk 3
      ⟨38, 39, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_63 :
    m9t10_04bbaa_odBoxOk 3
      ⟨39, 40, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_64 :
    m9t10_04bbaa_odBoxOk 3
      ⟨40, 41, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_65 :
    m9t10_04bbaa_odBoxOk 3
      ⟨41, 42, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_66 :
    m9t10_04bbaa_odBoxOk 3
      ⟨42, 43, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_67 :
    m9t10_04bbaa_odBoxOk 3
      ⟨43, 45, 4, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_68 :
    m9t10_04bbaa_odBoxOk 3
      ⟨45, 47, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_69 :
    m9t10_04bbaa_odBoxOk 3
      ⟨47, 49, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_70 :
    m9t10_04bbaa_odBoxOk 3
      ⟨49, 51, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_71 :
    m9t10_04bbaa_odBoxOk 3
      ⟨51, 53, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_72 :
    m9t10_04bbaa_odBoxOk 3
      ⟨53, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_73 :
    m9t10_04bbaa_odBoxOk 3
      ⟨55, 57, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_74 :
    m9t10_04bbaa_odBoxOk 3
      ⟨57, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_75 :
    m9t10_04bbaa_odBoxOk 3
      ⟨59, 61, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_76 :
    m9t10_04bbaa_odBoxOk 3
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_77 :
    m9t10_04bbaa_odBoxOk 3
      ⟨63, 65, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_78 :
    m9t10_04bbaa_odBoxOk 3
      ⟨65, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_79 :
    m9t10_04bbaa_odBoxOk 3
      ⟨69, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_80 :
    m9t10_04bbaa_odBoxOk 3
      ⟨73, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_81 :
    m9t10_04bbaa_odBoxOk 3
      ⟨77, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_82 :
    m9t10_04bbaa_odBoxOk 3
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_83 :
    m9t10_04bbaa_odBoxOk 3
      ⟨85, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_84 :
    m9t10_04bbaa_odBoxOk 3
      ⟨89, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_85 :
    m9t10_04bbaa_odBoxOk 3
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_86 :
    m9t10_04bbaa_odBoxOk 3
      ⟨97, 105, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_87 :
    m9t10_04bbaa_odBoxOk 3
      ⟨105, 113, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_88 :
    m9t10_04bbaa_odBoxOk 3
      ⟨113, 121, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_89 :
    m9t10_04bbaa_odBoxOk 3
      ⟨121, 129, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_90 :
    m9t10_04bbaa_odBoxOk 3
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_91 :
    m9t10_04bbaa_odBoxOk 3
      ⟨137, 145, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_92 :
    m9t10_04bbaa_odBoxOk 3
      ⟨145, 153, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_93 :
    m9t10_04bbaa_odBoxOk 3
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_94 :
    m9t10_04bbaa_odBoxOk 3
      ⟨161, 177, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_95 :
    m9t10_04bbaa_odBoxOk 3
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 3
      48 1
      36 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 3
      48 1
      4 1 (m9t10_04bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_59 <|
  hr
private theorem m9t10_04bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 3
      48 1
      36 4 m9t10_04bbaa_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od3_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_04bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 3
      48 1
      4 1 m9t10_04bbaa_od3_boxes = true :=
  m9t10_04bbaa_od3_ok_s0 <|
  m9t10_04bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
