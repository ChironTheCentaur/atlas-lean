/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B31aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.305,1.3075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_31a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_31a_od3_0 :
    m5b_31a_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_1 :
    m5b_31a_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_2 :
    m5b_31a_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_3 :
    m5b_31a_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_4 :
    m5b_31a_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_5 :
    m5b_31a_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_6 :
    m5b_31a_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_7 :
    m5b_31a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_8 :
    m5b_31a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_9 :
    m5b_31a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_10 :
    m5b_31a_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_11 :
    m5b_31a_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_12 :
    m5b_31a_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_13 :
    m5b_31a_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_14 :
    m5b_31a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_15 :
    m5b_31a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_16 :
    m5b_31a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_17 :
    m5b_31a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_18 :
    m5b_31a_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_19 :
    m5b_31a_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_20 :
    m5b_31a_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_21 :
    m5b_31a_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_22 :
    m5b_31a_odBoxOk 3
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_23 :
    m5b_31a_odBoxOk 3
      ⟨299, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_24 :
    m5b_31a_odBoxOk 3
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_25 :
    m5b_31a_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_26 :
    m5b_31a_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_27 :
    m5b_31a_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_28 :
    m5b_31a_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_29 :
    m5b_31a_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_30 :
    m5b_31a_odBoxOk 3
      ⟨313, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_31 :
    m5b_31a_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_32 :
    m5b_31a_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_33 :
    m5b_31a_odBoxOk 3
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_34 :
    m5b_31a_odBoxOk 3
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_35 :
    m5b_31a_odBoxOk 3
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_36 :
    m5b_31a_odBoxOk 3
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_37 :
    m5b_31a_odBoxOk 3
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_38 :
    m5b_31a_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_39 :
    m5b_31a_odBoxOk 3
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_40 :
    m5b_31a_odBoxOk 3
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_41 :
    m5b_31a_odBoxOk 3
      ⟨351, 355, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_42 :
    m5b_31a_odBoxOk 3
      ⟨355, 359, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_43 :
    m5b_31a_odBoxOk 3
      ⟨359, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_44 :
    m5b_31a_odBoxOk 3
      ⟨367, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_45 :
    m5b_31a_odBoxOk 3
      ⟨375, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_46 :
    m5b_31a_odBoxOk 3
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_47 :
    m5b_31a_odBoxOk 3
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_48 :
    m5b_31a_odBoxOk 3
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_49 :
    m5b_31a_odBoxOk 3
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_50 :
    m5b_31a_odBoxOk 3
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_51 :
    m5b_31a_odBoxOk 3
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_52 :
    m5b_31a_odBoxOk 3
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_53 :
    m5b_31a_odBoxOk 3
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_54 :
    m5b_31a_odBoxOk 3
      ⟨447, 455, 64, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_55 :
    m5b_31a_odBoxOk 3
      ⟨455, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_56 :
    m5b_31a_odBoxOk 3
      ⟨471, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_57 :
    m5b_31a_odBoxOk 3
      ⟨487, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_58 :
    m5b_31a_odBoxOk 3
      ⟨503, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_59 :
    m5b_31a_odBoxOk 3
      ⟨519, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_60 :
    m5b_31a_odBoxOk 3
      ⟨535, 551, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_61 :
    m5b_31a_odBoxOk 3
      ⟨551, 567, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_62 :
    m5b_31a_odBoxOk 3
      ⟨567, 583, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_63 :
    m5b_31a_odBoxOk 3
      ⟨583, 599, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_64 :
    m5b_31a_odBoxOk 3
      ⟨599, 615, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_65 :
    m5b_31a_odBoxOk 3
      ⟨615, 631, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_66 :
    m5b_31a_odBoxOk 3
      ⟨631, 647, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_67 :
    m5b_31a_odBoxOk 3
      ⟨647, 663, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_68 :
    m5b_31a_odBoxOk 3
      ⟨663, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_69 :
    m5b_31a_odBoxOk 3
      ⟨695, 727, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_70 :
    m5b_31a_odBoxOk 3
      ⟨727, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_71 :
    m5b_31a_odBoxOk 3
      ⟨759, 791, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_72 :
    m5b_31a_odBoxOk 3
      ⟨791, 823, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_73 :
    m5b_31a_odBoxOk 3
      ⟨823, 855, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_74 :
    m5b_31a_odBoxOk 3
      ⟨855, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_75 :
    m5b_31a_odBoxOk 3
      ⟨887, 919, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_76 :
    m5b_31a_odBoxOk 3
      ⟨919, 951, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_77 :
    m5b_31a_odBoxOk 3
      ⟨951, 983, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_78 :
    m5b_31a_odBoxOk 3
      ⟨983, 1015, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_79 :
    m5b_31a_odBoxOk 3
      ⟨1015, 1047, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_80 :
    m5b_31a_odBoxOk 3
      ⟨1047, 1111, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_81 :
    m5b_31a_odBoxOk 3
      ⟨1111, 1175, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_82 :
    m5b_31a_odBoxOk 3
      ⟨1175, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_83 :
    m5b_31a_odBoxOk 3
      ⟨1239, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_84 :
    m5b_31a_odBoxOk 3
      ⟨1303, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_85 :
    m5b_31a_odBoxOk 3
      ⟨1367, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_86 :
    m5b_31a_odBoxOk 3
      ⟨1431, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_87 :
    m5b_31a_odBoxOk 3
      ⟨1495, 1559, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_88 :
    m5b_31a_odBoxOk 3
      ⟨1559, 1623, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_89 :
    m5b_31a_odBoxOk 3
      ⟨1623, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_90 :
    m5b_31a_odBoxOk 3
      ⟨1687, 1751, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_91 :
    m5b_31a_odBoxOk 3
      ⟨1751, 1879, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_92 :
    m5b_31a_odBoxOk 3
      ⟨1879, 2007, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_93 :
    m5b_31a_odBoxOk 3
      ⟨2007, 2135, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_94 :
    m5b_31a_odBoxOk 3
      ⟨2135, 2263, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_95 :
    m5b_31a_odBoxOk 3
      ⟨2263, 2391, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_96 :
    m5b_31a_odBoxOk 3
      ⟨2391, 2519, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_97 :
    m5b_31a_odBoxOk 3
      ⟨2519, 2647, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_98 :
    m5b_31a_odBoxOk 3
      ⟨2647, 2775, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_99 :
    m5b_31a_odBoxOk 3
      ⟨2775, 2903, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_100 :
    m5b_31a_odBoxOk 3
      ⟨2903, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_31a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_31a_pPos m5b_31a_pNeg m5b_31a_pPosCol m5b_31a_pNegCol
      1021 1024 2610 2615 2000 3
      48 1
      535 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_31a_pPos m5b_31a_pNeg m5b_31a_pPosCol m5b_31a_pNegCol
      1021 1024 2610 2615 2000 3
      48 1
      4 1 (m5b_31a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_59 <|
  hr
private theorem m5b_31a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_31a_pPos m5b_31a_pNeg m5b_31a_pPosCol m5b_31a_pNegCol
      1021 1024 2610 2615 2000 3
      48 1
      535 64 m5b_31a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_31a_od3_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_31a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_31a_pPos m5b_31a_pNeg m5b_31a_pPosCol m5b_31a_pNegCol
      1021 1024 2610 2615 2000 3
      48 1
      4 1 m5b_31a_od3_boxes = true :=
  m5b_31a_od3_ok_s0 <|
  m5b_31a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
