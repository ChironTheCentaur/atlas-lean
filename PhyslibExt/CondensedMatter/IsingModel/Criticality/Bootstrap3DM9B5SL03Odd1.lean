/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL03Core

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.51675]x[1.379609,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9b5sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_03_od1_0 :
    m9b5sl_03_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_1 :
    m9b5sl_03_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_2 :
    m9b5sl_03_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_3 :
    m9b5sl_03_odBoxOk 1
      ⟨135, 143, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_4 :
    m9b5sl_03_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_5 :
    m9b5sl_03_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_6 :
    m9b5sl_03_odBoxOk 1
      ⟨159, 167, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_7 :
    m9b5sl_03_odBoxOk 1
      ⟨167, 175, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_8 :
    m9b5sl_03_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_9 :
    m9b5sl_03_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_10 :
    m9b5sl_03_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_11 :
    m9b5sl_03_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_12 :
    m9b5sl_03_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_13 :
    m9b5sl_03_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_14 :
    m9b5sl_03_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_15 :
    m9b5sl_03_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_16 :
    m9b5sl_03_odBoxOk 1
      ⟨239, 247, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_17 :
    m9b5sl_03_odBoxOk 1
      ⟨247, 255, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_18 :
    m9b5sl_03_odBoxOk 1
      ⟨255, 263, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_19 :
    m9b5sl_03_odBoxOk 1
      ⟨263, 271, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_20 :
    m9b5sl_03_odBoxOk 1
      ⟨271, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_21 :
    m9b5sl_03_odBoxOk 1
      ⟨279, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_22 :
    m9b5sl_03_odBoxOk 1
      ⟨287, 295, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_23 :
    m9b5sl_03_odBoxOk 1
      ⟨295, 303, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_24 :
    m9b5sl_03_odBoxOk 1
      ⟨303, 311, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_25 :
    m9b5sl_03_odBoxOk 1
      ⟨311, 319, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_26 :
    m9b5sl_03_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_27 :
    m9b5sl_03_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_28 :
    m9b5sl_03_odBoxOk 1
      ⟨335, 343, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_29 :
    m9b5sl_03_odBoxOk 1
      ⟨343, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_30 :
    m9b5sl_03_odBoxOk 1
      ⟨351, 359, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_31 :
    m9b5sl_03_odBoxOk 1
      ⟨359, 367, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_32 :
    m9b5sl_03_odBoxOk 1
      ⟨367, 375, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_33 :
    m9b5sl_03_odBoxOk 1
      ⟨375, 383, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_34 :
    m9b5sl_03_odBoxOk 1
      ⟨383, 391, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_35 :
    m9b5sl_03_odBoxOk 1
      ⟨391, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_36 :
    m9b5sl_03_odBoxOk 1
      ⟨407, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_37 :
    m9b5sl_03_odBoxOk 1
      ⟨423, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_38 :
    m9b5sl_03_odBoxOk 1
      ⟨439, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_39 :
    m9b5sl_03_odBoxOk 1
      ⟨455, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_40 :
    m9b5sl_03_odBoxOk 1
      ⟨471, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_41 :
    m9b5sl_03_odBoxOk 1
      ⟨487, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_42 :
    m9b5sl_03_odBoxOk 1
      ⟨503, 519, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_43 :
    m9b5sl_03_odBoxOk 1
      ⟨519, 535, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_44 :
    m9b5sl_03_odBoxOk 1
      ⟨535, 551, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_45 :
    m9b5sl_03_odBoxOk 1
      ⟨551, 567, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_46 :
    m9b5sl_03_odBoxOk 1
      ⟨567, 583, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_47 :
    m9b5sl_03_odBoxOk 1
      ⟨583, 599, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_48 :
    m9b5sl_03_odBoxOk 1
      ⟨599, 615, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_49 :
    m9b5sl_03_odBoxOk 1
      ⟨615, 631, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_50 :
    m9b5sl_03_odBoxOk 1
      ⟨631, 647, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_51 :
    m9b5sl_03_odBoxOk 1
      ⟨647, 663, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_52 :
    m9b5sl_03_odBoxOk 1
      ⟨663, 679, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_53 :
    m9b5sl_03_odBoxOk 1
      ⟨679, 695, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_54 :
    m9b5sl_03_odBoxOk 1
      ⟨695, 711, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_55 :
    m9b5sl_03_odBoxOk 1
      ⟨711, 727, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_56 :
    m9b5sl_03_odBoxOk 1
      ⟨727, 743, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_57 :
    m9b5sl_03_odBoxOk 1
      ⟨743, 759, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_58 :
    m9b5sl_03_odBoxOk 1
      ⟨759, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_59 :
    m9b5sl_03_odBoxOk 1
      ⟨775, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_60 :
    m9b5sl_03_odBoxOk 1
      ⟨807, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_61 :
    m9b5sl_03_odBoxOk 1
      ⟨839, 871, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_62 :
    m9b5sl_03_odBoxOk 1
      ⟨871, 903, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_63 :
    m9b5sl_03_odBoxOk 1
      ⟨903, 935, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_64 :
    m9b5sl_03_odBoxOk 1
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_65 :
    m9b5sl_03_odBoxOk 1
      ⟨967, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_66 :
    m9b5sl_03_odBoxOk 1
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_67 :
    m9b5sl_03_odBoxOk 1
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_68 :
    m9b5sl_03_odBoxOk 1
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_69 :
    m9b5sl_03_odBoxOk 1
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_70 :
    m9b5sl_03_odBoxOk 1
      ⟨1127, 1159, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_71 :
    m9b5sl_03_odBoxOk 1
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_72 :
    m9b5sl_03_odBoxOk 1
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_73 :
    m9b5sl_03_odBoxOk 1
      ⟨1223, 1287, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_74 :
    m9b5sl_03_odBoxOk 1
      ⟨1287, 1351, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_75 :
    m9b5sl_03_odBoxOk 1
      ⟨1351, 1415, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_76 :
    m9b5sl_03_odBoxOk 1
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_77 :
    m9b5sl_03_odBoxOk 1
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_78 :
    m9b5sl_03_odBoxOk 1
      ⟨1543, 1607, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_79 :
    m9b5sl_03_odBoxOk 1
      ⟨1607, 1671, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_80 :
    m9b5sl_03_odBoxOk 1
      ⟨1671, 1735, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_81 :
    m9b5sl_03_odBoxOk 1
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_82 :
    m9b5sl_03_odBoxOk 1
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_83 :
    m9b5sl_03_odBoxOk 1
      ⟨1863, 1991, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_84 :
    m9b5sl_03_odBoxOk 1
      ⟨1991, 2119, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_85 :
    m9b5sl_03_odBoxOk 1
      ⟨2119, 2247, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_86 :
    m9b5sl_03_odBoxOk 1
      ⟨2247, 2375, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_87 :
    m9b5sl_03_odBoxOk 1
      ⟨2375, 2503, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_88 :
    m9b5sl_03_odBoxOk 1
      ⟨2503, 2631, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_89 :
    m9b5sl_03_odBoxOk 1
      ⟨2631, 2759, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_90 :
    m9b5sl_03_odBoxOk 1
      ⟨2759, 2887, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_91 :
    m9b5sl_03_odBoxOk 1
      ⟨2887, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 1
      48 1
      807 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 1
      48 1
      2 1 (m9b5sl_03_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_59 <|
  hr
private theorem m9b5sl_03_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 1
      48 1
      807 64 m9b5sl_03_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od1_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_03_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 1
      48 1
      2 1 m9b5sl_03_od1_boxes = true :=
  m9b5sl_03_od1_ok_s0 <|
  m9b5sl_03_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
