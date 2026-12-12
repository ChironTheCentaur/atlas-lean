/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004bbaaCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.516875]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t10_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04bbaa_od8_0 :
    m9t10_04bbaa_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_1 :
    m9t10_04bbaa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_2 :
    m9t10_04bbaa_odBoxOk 8
      ⟨148, 149, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_3 :
    m9t10_04bbaa_odBoxOk 8
      ⟨149, 150, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_4 :
    m9t10_04bbaa_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_5 :
    m9t10_04bbaa_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_6 :
    m9t10_04bbaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_7 :
    m9t10_04bbaa_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_8 :
    m9t10_04bbaa_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_9 :
    m9t10_04bbaa_odBoxOk 8
      ⟨155, 156, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_10 :
    m9t10_04bbaa_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_11 :
    m9t10_04bbaa_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_12 :
    m9t10_04bbaa_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_13 :
    m9t10_04bbaa_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_14 :
    m9t10_04bbaa_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_15 :
    m9t10_04bbaa_odBoxOk 8
      ⟨317, 318, 32, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_16 :
    m9t10_04bbaa_odBoxOk 8
      ⟨636, 637, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_17 :
    m9t10_04bbaa_odBoxOk 8
      ⟨637, 638, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_18 :
    m9t10_04bbaa_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_19 :
    m9t10_04bbaa_odBoxOk 8
      ⟨639, 640, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_20 :
    m9t10_04bbaa_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_21 :
    m9t10_04bbaa_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_22 :
    m9t10_04bbaa_odBoxOk 8
      ⟨642, 643, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_23 :
    m9t10_04bbaa_odBoxOk 8
      ⟨643, 645, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_24 :
    m9t10_04bbaa_odBoxOk 8
      ⟨645, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_25 :
    m9t10_04bbaa_odBoxOk 8
      ⟨647, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_26 :
    m9t10_04bbaa_odBoxOk 8
      ⟨649, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_27 :
    m9t10_04bbaa_odBoxOk 8
      ⟨651, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_28 :
    m9t10_04bbaa_odBoxOk 8
      ⟨653, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_29 :
    m9t10_04bbaa_odBoxOk 8
      ⟨655, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_30 :
    m9t10_04bbaa_odBoxOk 8
      ⟨659, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_31 :
    m9t10_04bbaa_odBoxOk 8
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_32 :
    m9t10_04bbaa_odBoxOk 8
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_33 :
    m9t10_04bbaa_odBoxOk 8
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_34 :
    m9t10_04bbaa_odBoxOk 8
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_35 :
    m9t10_04bbaa_odBoxOk 8
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_36 :
    m9t10_04bbaa_odBoxOk 8
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_37 :
    m9t10_04bbaa_odBoxOk 8
      ⟨687, 695, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_38 :
    m9t10_04bbaa_odBoxOk 8
      ⟨695, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_39 :
    m9t10_04bbaa_odBoxOk 8
      ⟨703, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_40 :
    m9t10_04bbaa_odBoxOk 8
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_41 :
    m9t10_04bbaa_odBoxOk 8
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_42 :
    m9t10_04bbaa_odBoxOk 8
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_43 :
    m9t10_04bbaa_odBoxOk 8
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_44 :
    m9t10_04bbaa_odBoxOk 8
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_45 :
    m9t10_04bbaa_odBoxOk 8
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_46 :
    m9t10_04bbaa_odBoxOk 8
      ⟨759, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_47 :
    m9t10_04bbaa_odBoxOk 8
      ⟨767, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_48 :
    m9t10_04bbaa_odBoxOk 8
      ⟨775, 783, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_49 :
    m9t10_04bbaa_odBoxOk 8
      ⟨783, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_50 :
    m9t10_04bbaa_odBoxOk 8
      ⟨799, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_51 :
    m9t10_04bbaa_odBoxOk 8
      ⟨815, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_52 :
    m9t10_04bbaa_odBoxOk 8
      ⟨831, 847, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_53 :
    m9t10_04bbaa_odBoxOk 8
      ⟨847, 863, 64, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_54 :
    m9t10_04bbaa_odBoxOk 8
      ⟨863, 879, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_55 :
    m9t10_04bbaa_odBoxOk 8
      ⟨879, 895, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_56 :
    m9t10_04bbaa_odBoxOk 8
      ⟨895, 911, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_57 :
    m9t10_04bbaa_odBoxOk 8
      ⟨911, 927, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_58 :
    m9t10_04bbaa_odBoxOk 8
      ⟨927, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_59 :
    m9t10_04bbaa_odBoxOk 8
      ⟨943, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_60 :
    m9t10_04bbaa_odBoxOk 8
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_61 :
    m9t10_04bbaa_odBoxOk 8
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_62 :
    m9t10_04bbaa_odBoxOk 8
      ⟨991, 1023, 64, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_63 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1023, 1055, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_64 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1055, 1087, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_65 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1087, 1119, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_66 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_67 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_68 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_69 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_70 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_71 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_72 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_73 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1343, 1375, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_74 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1375, 1407, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_75 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1407, 1471, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_76 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1471, 1535, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_77 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1535, 1599, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_78 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1599, 1663, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_79 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1663, 1727, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_80 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1727, 1791, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_81 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_82 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1855, 1919, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_83 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1919, 1983, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_84 :
    m9t10_04bbaa_odBoxOk 8
      ⟨1983, 2047, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_85 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2047, 2111, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_86 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2111, 2175, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_87 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2175, 2303, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_88 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2303, 2431, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_89 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2431, 2559, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_90 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2559, 2687, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_91 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2687, 2815, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_92 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2815, 2943, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_93 :
    m9t10_04bbaa_odBoxOk 8
      ⟨2943, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 8
      48 1
      959 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 8
      48 1
      9 1 (m9t10_04bbaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_59 <|
  hr
private theorem m9t10_04bbaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 8
      48 1
      959 64 m9t10_04bbaa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od8_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_04bbaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 8
      48 1
      9 1 m9t10_04bbaa_od8_boxes = true :=
  m9t10_04bbaa_od8_ok_s0 <|
  m9t10_04bbaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
