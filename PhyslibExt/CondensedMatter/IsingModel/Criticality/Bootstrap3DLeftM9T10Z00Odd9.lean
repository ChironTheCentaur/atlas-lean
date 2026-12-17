/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Z00Core

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t10z_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10z_00_od9_0 :
    m9t10z_00_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_1 :
    m9t10z_00_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_2 :
    m9t10z_00_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_3 :
    m9t10z_00_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_4 :
    m9t10z_00_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_5 :
    m9t10z_00_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_6 :
    m9t10z_00_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_7 :
    m9t10z_00_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_8 :
    m9t10z_00_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_9 :
    m9t10z_00_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_10 :
    m9t10z_00_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_11 :
    m9t10z_00_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_12 :
    m9t10z_00_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_13 :
    m9t10z_00_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_14 :
    m9t10z_00_odBoxOk 9
      ⟨679, 680, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_15 :
    m9t10z_00_odBoxOk 9
      ⟨680, 681, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_16 :
    m9t10z_00_odBoxOk 9
      ⟨681, 682, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_17 :
    m9t10z_00_odBoxOk 9
      ⟨682, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_18 :
    m9t10z_00_odBoxOk 9
      ⟨683, 684, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_19 :
    m9t10z_00_odBoxOk 9
      ⟨684, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_20 :
    m9t10z_00_odBoxOk 9
      ⟨685, 686, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_21 :
    m9t10z_00_odBoxOk 9
      ⟨686, 687, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_22 :
    m9t10z_00_odBoxOk 9
      ⟨687, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_23 :
    m9t10z_00_odBoxOk 9
      ⟨689, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_24 :
    m9t10z_00_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_25 :
    m9t10z_00_odBoxOk 9
      ⟨693, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_26 :
    m9t10z_00_odBoxOk 9
      ⟨695, 699, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_27 :
    m9t10z_00_odBoxOk 9
      ⟨699, 703, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_28 :
    m9t10z_00_odBoxOk 9
      ⟨703, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_29 :
    m9t10z_00_odBoxOk 9
      ⟨707, 711, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_30 :
    m9t10z_00_odBoxOk 9
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_31 :
    m9t10z_00_odBoxOk 9
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_32 :
    m9t10z_00_odBoxOk 9
      ⟨719, 727, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_33 :
    m9t10z_00_odBoxOk 9
      ⟨727, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_34 :
    m9t10z_00_odBoxOk 9
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_35 :
    m9t10z_00_odBoxOk 9
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_36 :
    m9t10z_00_odBoxOk 9
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_37 :
    m9t10z_00_odBoxOk 9
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_38 :
    m9t10z_00_odBoxOk 9
      ⟨767, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_39 :
    m9t10z_00_odBoxOk 9
      ⟨775, 783, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_40 :
    m9t10z_00_odBoxOk 9
      ⟨783, 791, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_41 :
    m9t10z_00_odBoxOk 9
      ⟨791, 799, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_42 :
    m9t10z_00_odBoxOk 9
      ⟨799, 815, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_43 :
    m9t10z_00_odBoxOk 9
      ⟨815, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_44 :
    m9t10z_00_odBoxOk 9
      ⟨831, 847, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_45 :
    m9t10z_00_odBoxOk 9
      ⟨847, 863, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_46 :
    m9t10z_00_odBoxOk 9
      ⟨863, 879, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_47 :
    m9t10z_00_odBoxOk 9
      ⟨879, 895, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_48 :
    m9t10z_00_odBoxOk 9
      ⟨895, 911, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_49 :
    m9t10z_00_odBoxOk 9
      ⟨911, 927, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_50 :
    m9t10z_00_odBoxOk 9
      ⟨927, 943, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_51 :
    m9t10z_00_odBoxOk 9
      ⟨943, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_52 :
    m9t10z_00_odBoxOk 9
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_53 :
    m9t10z_00_odBoxOk 9
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_54 :
    m9t10z_00_odBoxOk 9
      ⟨991, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_55 :
    m9t10z_00_odBoxOk 9
      ⟨1007, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_56 :
    m9t10z_00_odBoxOk 9
      ⟨1023, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_57 :
    m9t10z_00_odBoxOk 9
      ⟨1039, 1071, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_58 :
    m9t10z_00_odBoxOk 9
      ⟨1071, 1103, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_59 :
    m9t10z_00_odBoxOk 9
      ⟨1103, 1135, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_60 :
    m9t10z_00_odBoxOk 9
      ⟨1135, 1167, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_61 :
    m9t10z_00_odBoxOk 9
      ⟨1167, 1199, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_62 :
    m9t10z_00_odBoxOk 9
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_63 :
    m9t10z_00_odBoxOk 9
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_64 :
    m9t10z_00_odBoxOk 9
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_65 :
    m9t10z_00_odBoxOk 9
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_66 :
    m9t10z_00_odBoxOk 9
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_67 :
    m9t10z_00_odBoxOk 9
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_68 :
    m9t10z_00_odBoxOk 9
      ⟨1391, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_69 :
    m9t10z_00_odBoxOk 9
      ⟨1423, 1455, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_70 :
    m9t10z_00_odBoxOk 9
      ⟨1455, 1487, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_71 :
    m9t10z_00_odBoxOk 9
      ⟨1487, 1519, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_72 :
    m9t10z_00_odBoxOk 9
      ⟨1519, 1551, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_73 :
    m9t10z_00_odBoxOk 9
      ⟨1551, 1615, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_74 :
    m9t10z_00_odBoxOk 9
      ⟨1615, 1679, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_75 :
    m9t10z_00_odBoxOk 9
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_76 :
    m9t10z_00_odBoxOk 9
      ⟨1743, 1807, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_77 :
    m9t10z_00_odBoxOk 9
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_78 :
    m9t10z_00_odBoxOk 9
      ⟨1871, 1935, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_79 :
    m9t10z_00_odBoxOk 9
      ⟨1935, 1999, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_80 :
    m9t10z_00_odBoxOk 9
      ⟨1999, 2063, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_81 :
    m9t10z_00_odBoxOk 9
      ⟨2063, 2127, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_82 :
    m9t10z_00_odBoxOk 9
      ⟨2127, 2191, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_83 :
    m9t10z_00_odBoxOk 9
      ⟨2191, 2255, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_84 :
    m9t10z_00_odBoxOk 9
      ⟨2255, 2319, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_85 :
    m9t10z_00_odBoxOk 9
      ⟨2319, 2383, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_86 :
    m9t10z_00_odBoxOk 9
      ⟨2383, 2447, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_87 :
    m9t10z_00_odBoxOk 9
      ⟨2447, 2575, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_88 :
    m9t10z_00_odBoxOk 9
      ⟨2575, 2703, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_89 :
    m9t10z_00_odBoxOk 9
      ⟨2703, 2831, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_90 :
    m9t10z_00_odBoxOk 9
      ⟨5662, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_91 :
    m9t10z_00_odBoxOk 9
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 9
      48 1
      1135 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 9
      48 1
      10 1 (m9t10z_00_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_59 <|
  hr
private theorem m9t10z_00_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 9
      48 1
      1135 64 m9t10z_00_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od9_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10z_00_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 9
      48 1
      10 1 m9t10z_00_od9_boxes = true :=
  m9t10z_00_od9_ok_s0 <|
  m9t10z_00_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
