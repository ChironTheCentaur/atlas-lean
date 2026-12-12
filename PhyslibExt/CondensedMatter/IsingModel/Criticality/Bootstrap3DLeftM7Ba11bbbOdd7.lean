/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba11bbbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.30375,1.305]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7ba_11bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_11bbb_od7_0 :
    m7ba_11bbb_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_1 :
    m7ba_11bbb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_2 :
    m7ba_11bbb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_3 :
    m7ba_11bbb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_4 :
    m7ba_11bbb_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_5 :
    m7ba_11bbb_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_6 :
    m7ba_11bbb_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_7 :
    m7ba_11bbb_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_8 :
    m7ba_11bbb_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_9 :
    m7ba_11bbb_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_10 :
    m7ba_11bbb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_11 :
    m7ba_11bbb_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_12 :
    m7ba_11bbb_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_13 :
    m7ba_11bbb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_14 :
    m7ba_11bbb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_15 :
    m7ba_11bbb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_16 :
    m7ba_11bbb_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_17 :
    m7ba_11bbb_odBoxOk 7
      ⟨279, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_18 :
    m7ba_11bbb_odBoxOk 7
      ⟨281, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_19 :
    m7ba_11bbb_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_20 :
    m7ba_11bbb_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_21 :
    m7ba_11bbb_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_22 :
    m7ba_11bbb_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_23 :
    m7ba_11bbb_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_24 :
    m7ba_11bbb_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_25 :
    m7ba_11bbb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_26 :
    m7ba_11bbb_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_27 :
    m7ba_11bbb_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_28 :
    m7ba_11bbb_odBoxOk 7
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_29 :
    m7ba_11bbb_odBoxOk 7
      ⟨303, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_30 :
    m7ba_11bbb_odBoxOk 7
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_31 :
    m7ba_11bbb_odBoxOk 7
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_32 :
    m7ba_11bbb_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_33 :
    m7ba_11bbb_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_34 :
    m7ba_11bbb_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_35 :
    m7ba_11bbb_odBoxOk 7
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_36 :
    m7ba_11bbb_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_37 :
    m7ba_11bbb_odBoxOk 7
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_38 :
    m7ba_11bbb_odBoxOk 7
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_39 :
    m7ba_11bbb_odBoxOk 7
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_40 :
    m7ba_11bbb_odBoxOk 7
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_41 :
    m7ba_11bbb_odBoxOk 7
      ⟨351, 359, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_42 :
    m7ba_11bbb_odBoxOk 7
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_43 :
    m7ba_11bbb_odBoxOk 7
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_44 :
    m7ba_11bbb_odBoxOk 7
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_45 :
    m7ba_11bbb_odBoxOk 7
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_46 :
    m7ba_11bbb_odBoxOk 7
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_47 :
    m7ba_11bbb_odBoxOk 7
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_48 :
    m7ba_11bbb_odBoxOk 7
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_49 :
    m7ba_11bbb_odBoxOk 7
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_50 :
    m7ba_11bbb_odBoxOk 7
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_51 :
    m7ba_11bbb_odBoxOk 7
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_52 :
    m7ba_11bbb_odBoxOk 7
      ⟨439, 447, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_53 :
    m7ba_11bbb_odBoxOk 7
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_54 :
    m7ba_11bbb_odBoxOk 7
      ⟨455, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_55 :
    m7ba_11bbb_odBoxOk 7
      ⟨471, 487, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_56 :
    m7ba_11bbb_odBoxOk 7
      ⟨487, 503, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_57 :
    m7ba_11bbb_odBoxOk 7
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_58 :
    m7ba_11bbb_odBoxOk 7
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_59 :
    m7ba_11bbb_odBoxOk 7
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_60 :
    m7ba_11bbb_odBoxOk 7
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_61 :
    m7ba_11bbb_odBoxOk 7
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_62 :
    m7ba_11bbb_odBoxOk 7
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_63 :
    m7ba_11bbb_odBoxOk 7
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_64 :
    m7ba_11bbb_odBoxOk 7
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_65 :
    m7ba_11bbb_odBoxOk 7
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_66 :
    m7ba_11bbb_odBoxOk 7
      ⟨647, 679, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_67 :
    m7ba_11bbb_odBoxOk 7
      ⟨679, 711, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_68 :
    m7ba_11bbb_odBoxOk 7
      ⟨711, 743, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_69 :
    m7ba_11bbb_odBoxOk 7
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_70 :
    m7ba_11bbb_odBoxOk 7
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_71 :
    m7ba_11bbb_odBoxOk 7
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_72 :
    m7ba_11bbb_odBoxOk 7
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_73 :
    m7ba_11bbb_odBoxOk 7
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_74 :
    m7ba_11bbb_odBoxOk 7
      ⟨903, 935, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_75 :
    m7ba_11bbb_odBoxOk 7
      ⟨935, 967, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_76 :
    m7ba_11bbb_odBoxOk 7
      ⟨967, 999, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_77 :
    m7ba_11bbb_odBoxOk 7
      ⟨999, 1031, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_78 :
    m7ba_11bbb_odBoxOk 7
      ⟨1031, 1095, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_79 :
    m7ba_11bbb_odBoxOk 7
      ⟨1095, 1159, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_80 :
    m7ba_11bbb_odBoxOk 7
      ⟨1159, 1223, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_81 :
    m7ba_11bbb_odBoxOk 7
      ⟨1223, 1287, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_82 :
    m7ba_11bbb_odBoxOk 7
      ⟨1287, 1351, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_83 :
    m7ba_11bbb_odBoxOk 7
      ⟨1351, 1415, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_84 :
    m7ba_11bbb_odBoxOk 7
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_85 :
    m7ba_11bbb_odBoxOk 7
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bbb_pPos m7ba_11bbb_pNeg m7ba_11bbb_pPosCol m7ba_11bbb_pNegCol
      2057 2060 5215 5220 4000 7
      48 1
      551 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bbb_pPos m7ba_11bbb_pNeg m7ba_11bbb_pPosCol m7ba_11bbb_pNegCol
      2057 2060 5215 5220 4000 7
      48 1
      8 1 (m7ba_11bbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_59 <|
  hr
private theorem m7ba_11bbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bbb_pPos m7ba_11bbb_pNeg m7ba_11bbb_pPosCol m7ba_11bbb_pNegCol
      2057 2060 5215 5220 4000 7
      48 1
      551 32 m7ba_11bbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bbb_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_11bbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bbb_pPos m7ba_11bbb_pNeg m7ba_11bbb_pPosCol m7ba_11bbb_pNegCol
      2057 2060 5215 5220 4000 7
      48 1
      8 1 m7ba_11bbb_od7_boxes = true :=
  m7ba_11bbb_od7_ok_s0 <|
  m7ba_11bbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
