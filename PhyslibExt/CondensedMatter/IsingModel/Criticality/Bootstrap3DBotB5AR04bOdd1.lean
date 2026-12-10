/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04bCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.381375,1.382083]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5ar_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_04b_od1_0 :
    b5ar_04b_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_1 :
    b5ar_04b_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_2 :
    b5ar_04b_odBoxOk 1
      ⟨131, 135, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_3 :
    b5ar_04b_odBoxOk 1
      ⟨135, 143, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_4 :
    b5ar_04b_odBoxOk 1
      ⟨143, 151, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_5 :
    b5ar_04b_odBoxOk 1
      ⟨151, 159, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_6 :
    b5ar_04b_odBoxOk 1
      ⟨159, 167, 64, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_7 :
    b5ar_04b_odBoxOk 1
      ⟨167, 175, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_8 :
    b5ar_04b_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_9 :
    b5ar_04b_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_10 :
    b5ar_04b_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_11 :
    b5ar_04b_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_12 :
    b5ar_04b_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_13 :
    b5ar_04b_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_14 :
    b5ar_04b_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_15 :
    b5ar_04b_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_16 :
    b5ar_04b_odBoxOk 1
      ⟨239, 247, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_17 :
    b5ar_04b_odBoxOk 1
      ⟨247, 255, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_18 :
    b5ar_04b_odBoxOk 1
      ⟨255, 263, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_19 :
    b5ar_04b_odBoxOk 1
      ⟨263, 271, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_20 :
    b5ar_04b_odBoxOk 1
      ⟨271, 279, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_21 :
    b5ar_04b_odBoxOk 1
      ⟨279, 287, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_22 :
    b5ar_04b_odBoxOk 1
      ⟨287, 295, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_23 :
    b5ar_04b_odBoxOk 1
      ⟨295, 303, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_24 :
    b5ar_04b_odBoxOk 1
      ⟨303, 311, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_25 :
    b5ar_04b_odBoxOk 1
      ⟨311, 319, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_26 :
    b5ar_04b_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_27 :
    b5ar_04b_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_28 :
    b5ar_04b_odBoxOk 1
      ⟨335, 343, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_29 :
    b5ar_04b_odBoxOk 1
      ⟨343, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_30 :
    b5ar_04b_odBoxOk 1
      ⟨351, 359, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_31 :
    b5ar_04b_odBoxOk 1
      ⟨359, 367, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_32 :
    b5ar_04b_odBoxOk 1
      ⟨367, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_33 :
    b5ar_04b_odBoxOk 1
      ⟨383, 399, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_34 :
    b5ar_04b_odBoxOk 1
      ⟨399, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_35 :
    b5ar_04b_odBoxOk 1
      ⟨415, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_36 :
    b5ar_04b_odBoxOk 1
      ⟨431, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_37 :
    b5ar_04b_odBoxOk 1
      ⟨447, 463, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_38 :
    b5ar_04b_odBoxOk 1
      ⟨463, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_39 :
    b5ar_04b_odBoxOk 1
      ⟨479, 495, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_40 :
    b5ar_04b_odBoxOk 1
      ⟨495, 511, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_41 :
    b5ar_04b_odBoxOk 1
      ⟨511, 527, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_42 :
    b5ar_04b_odBoxOk 1
      ⟨527, 543, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_43 :
    b5ar_04b_odBoxOk 1
      ⟨543, 559, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_44 :
    b5ar_04b_odBoxOk 1
      ⟨559, 575, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_45 :
    b5ar_04b_odBoxOk 1
      ⟨575, 591, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_46 :
    b5ar_04b_odBoxOk 1
      ⟨591, 607, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_47 :
    b5ar_04b_odBoxOk 1
      ⟨607, 623, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_48 :
    b5ar_04b_odBoxOk 1
      ⟨623, 639, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_49 :
    b5ar_04b_odBoxOk 1
      ⟨639, 655, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_50 :
    b5ar_04b_odBoxOk 1
      ⟨655, 671, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_51 :
    b5ar_04b_odBoxOk 1
      ⟨671, 687, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_52 :
    b5ar_04b_odBoxOk 1
      ⟨687, 703, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_53 :
    b5ar_04b_odBoxOk 1
      ⟨703, 719, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_54 :
    b5ar_04b_odBoxOk 1
      ⟨719, 735, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_55 :
    b5ar_04b_odBoxOk 1
      ⟨735, 751, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_56 :
    b5ar_04b_odBoxOk 1
      ⟨751, 767, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_57 :
    b5ar_04b_odBoxOk 1
      ⟨767, 783, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_58 :
    b5ar_04b_odBoxOk 1
      ⟨783, 799, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_59 :
    b5ar_04b_odBoxOk 1
      ⟨799, 815, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_60 :
    b5ar_04b_odBoxOk 1
      ⟨815, 831, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_61 :
    b5ar_04b_odBoxOk 1
      ⟨831, 847, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_62 :
    b5ar_04b_odBoxOk 1
      ⟨847, 863, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_63 :
    b5ar_04b_odBoxOk 1
      ⟨863, 895, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_64 :
    b5ar_04b_odBoxOk 1
      ⟨895, 927, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_65 :
    b5ar_04b_odBoxOk 1
      ⟨927, 959, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_66 :
    b5ar_04b_odBoxOk 1
      ⟨959, 991, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_67 :
    b5ar_04b_odBoxOk 1
      ⟨991, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_68 :
    b5ar_04b_odBoxOk 1
      ⟨1023, 1055, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_69 :
    b5ar_04b_odBoxOk 1
      ⟨1055, 1087, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_70 :
    b5ar_04b_odBoxOk 1
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_71 :
    b5ar_04b_odBoxOk 1
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_72 :
    b5ar_04b_odBoxOk 1
      ⟨1151, 1215, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_73 :
    b5ar_04b_odBoxOk 1
      ⟨1215, 1279, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_74 :
    b5ar_04b_odBoxOk 1
      ⟨1279, 1343, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_75 :
    b5ar_04b_odBoxOk 1
      ⟨1343, 1407, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_76 :
    b5ar_04b_odBoxOk 1
      ⟨1407, 1471, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_77 :
    b5ar_04b_odBoxOk 1
      ⟨1471, 1535, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_78 :
    b5ar_04b_odBoxOk 1
      ⟨1535, 1599, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_79 :
    b5ar_04b_odBoxOk 1
      ⟨1599, 1727, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_80 :
    b5ar_04b_odBoxOk 1
      ⟨1727, 1855, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_81 :
    b5ar_04b_odBoxOk 1
      ⟨1855, 1983, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_82 :
    b5ar_04b_odBoxOk 1
      ⟨1983, 2111, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_83 :
    b5ar_04b_odBoxOk 1
      ⟨2111, 2239, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_84 :
    b5ar_04b_odBoxOk 1
      ⟨2239, 2367, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_85 :
    b5ar_04b_odBoxOk 1
      ⟨2367, 2495, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_86 :
    b5ar_04b_odBoxOk 1
      ⟨2495, 2751, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_87 :
    b5ar_04b_odBoxOk 1
      ⟨2751, 3007, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_88 :
    b5ar_04b_odBoxOk 1
      ⟨3007, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 1
      48 1
      815 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 1
      48 1
      2 1 (b5ar_04b_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_59 <|
  hr
private theorem b5ar_04b_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 1
      48 1
      815 64 b5ar_04b_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od1_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_04b_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 1
      48 1
      2 1 b5ar_04b_od1_boxes = true :=
  b5ar_04b_od1_ok_s0 <|
  b5ar_04b_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
