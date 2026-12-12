/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.404125,1.40425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t11_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbabb_od3_0 :
    m9t11_04bbabb_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_1 :
    m9t11_04bbabb_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_2 :
    m9t11_04bbabb_odBoxOk 3
      ⟨259, 263, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_3 :
    m9t11_04bbabb_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_4 :
    m9t11_04bbabb_odBoxOk 3
      ⟨267, 271, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_5 :
    m9t11_04bbabb_odBoxOk 3
      ⟨271, 275, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_6 :
    m9t11_04bbabb_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_7 :
    m9t11_04bbabb_odBoxOk 3
      ⟨279, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_8 :
    m9t11_04bbabb_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_9 :
    m9t11_04bbabb_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_10 :
    m9t11_04bbabb_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_11 :
    m9t11_04bbabb_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_12 :
    m9t11_04bbabb_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_13 :
    m9t11_04bbabb_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_14 :
    m9t11_04bbabb_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_15 :
    m9t11_04bbabb_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_16 :
    m9t11_04bbabb_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_17 :
    m9t11_04bbabb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_18 :
    m9t11_04bbabb_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_19 :
    m9t11_04bbabb_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_20 :
    m9t11_04bbabb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_21 :
    m9t11_04bbabb_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_22 :
    m9t11_04bbabb_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_23 :
    m9t11_04bbabb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_24 :
    m9t11_04bbabb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_25 :
    m9t11_04bbabb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_26 :
    m9t11_04bbabb_odBoxOk 3
      ⟨304, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_27 :
    m9t11_04bbabb_odBoxOk 3
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_28 :
    m9t11_04bbabb_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_29 :
    m9t11_04bbabb_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_30 :
    m9t11_04bbabb_odBoxOk 3
      ⟨311, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_31 :
    m9t11_04bbabb_odBoxOk 3
      ⟨313, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_32 :
    m9t11_04bbabb_odBoxOk 3
      ⟨315, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_33 :
    m9t11_04bbabb_odBoxOk 3
      ⟨319, 323, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_34 :
    m9t11_04bbabb_odBoxOk 3
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_35 :
    m9t11_04bbabb_odBoxOk 3
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_36 :
    m9t11_04bbabb_odBoxOk 3
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_37 :
    m9t11_04bbabb_odBoxOk 3
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_38 :
    m9t11_04bbabb_odBoxOk 3
      ⟨339, 343, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_39 :
    m9t11_04bbabb_odBoxOk 3
      ⟨343, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_40 :
    m9t11_04bbabb_odBoxOk 3
      ⟨351, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_41 :
    m9t11_04bbabb_odBoxOk 3
      ⟨359, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_42 :
    m9t11_04bbabb_odBoxOk 3
      ⟨367, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_43 :
    m9t11_04bbabb_odBoxOk 3
      ⟨375, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_44 :
    m9t11_04bbabb_odBoxOk 3
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_45 :
    m9t11_04bbabb_odBoxOk 3
      ⟨391, 399, 64, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_46 :
    m9t11_04bbabb_odBoxOk 3
      ⟨399, 407, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_47 :
    m9t11_04bbabb_odBoxOk 3
      ⟨407, 415, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_48 :
    m9t11_04bbabb_odBoxOk 3
      ⟨415, 423, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_49 :
    m9t11_04bbabb_odBoxOk 3
      ⟨423, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_50 :
    m9t11_04bbabb_odBoxOk 3
      ⟨439, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_51 :
    m9t11_04bbabb_odBoxOk 3
      ⟨455, 471, 64, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_52 :
    m9t11_04bbabb_odBoxOk 3
      ⟨471, 487, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_53 :
    m9t11_04bbabb_odBoxOk 3
      ⟨487, 503, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_54 :
    m9t11_04bbabb_odBoxOk 3
      ⟨503, 519, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_55 :
    m9t11_04bbabb_odBoxOk 3
      ⟨519, 535, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_56 :
    m9t11_04bbabb_odBoxOk 3
      ⟨535, 551, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_57 :
    m9t11_04bbabb_odBoxOk 3
      ⟨551, 567, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_58 :
    m9t11_04bbabb_odBoxOk 3
      ⟨567, 583, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_59 :
    m9t11_04bbabb_odBoxOk 3
      ⟨583, 599, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_60 :
    m9t11_04bbabb_odBoxOk 3
      ⟨599, 615, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_61 :
    m9t11_04bbabb_odBoxOk 3
      ⟨615, 631, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_62 :
    m9t11_04bbabb_odBoxOk 3
      ⟨631, 663, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_63 :
    m9t11_04bbabb_odBoxOk 3
      ⟨663, 695, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_64 :
    m9t11_04bbabb_odBoxOk 3
      ⟨695, 727, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_65 :
    m9t11_04bbabb_odBoxOk 3
      ⟨727, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_66 :
    m9t11_04bbabb_odBoxOk 3
      ⟨759, 791, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_67 :
    m9t11_04bbabb_odBoxOk 3
      ⟨791, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_68 :
    m9t11_04bbabb_odBoxOk 3
      ⟨823, 855, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_69 :
    m9t11_04bbabb_odBoxOk 3
      ⟨855, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_70 :
    m9t11_04bbabb_odBoxOk 3
      ⟨887, 919, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_71 :
    m9t11_04bbabb_odBoxOk 3
      ⟨919, 951, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_72 :
    m9t11_04bbabb_odBoxOk 3
      ⟨951, 1015, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_73 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1015, 1079, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_74 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1079, 1143, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_75 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1143, 1207, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_76 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1207, 1271, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_77 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1271, 1335, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_78 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1335, 1399, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_79 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1399, 1463, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_80 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1463, 1591, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_81 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1591, 1719, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_82 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1719, 1847, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_83 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1847, 1975, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_84 :
    m9t11_04bbabb_odBoxOk 3
      ⟨1975, 2103, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_85 :
    m9t11_04bbabb_odBoxOk 3
      ⟨2103, 2231, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_86 :
    m9t11_04bbabb_odBoxOk 3
      ⟨2231, 2359, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_87 :
    m9t11_04bbabb_odBoxOk 3
      ⟨2359, 2615, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_88 :
    m9t11_04bbabb_odBoxOk 3
      ⟨2615, 2871, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_89 :
    m9t11_04bbabb_odBoxOk 3
      ⟨2871, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 3
      48 1
      599 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 3
      48 1
      4 1 (m9t11_04bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_59 <|
  hr
private theorem m9t11_04bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 3
      48 1
      599 64 m9t11_04bbabb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od3_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 3
      48 1
      4 1 m9t11_04bbabb_od3_boxes = true :=
  m9t11_04bbabb_od3_ok_s0 <|
  m9t11_04bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
