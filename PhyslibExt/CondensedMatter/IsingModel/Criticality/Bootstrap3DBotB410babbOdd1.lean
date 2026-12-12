/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babbCore

/-!
# Mixed Odd Chunk 1 for `[0.51735,0.5177]x[1.37375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_10babb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babb_od1_0 :
    b4_10babb_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_1 :
    b4_10babb_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_2 :
    b4_10babb_odBoxOk 1
      ⟨259, 263, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_3 :
    b4_10babb_odBoxOk 1
      ⟨263, 271, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_4 :
    b4_10babb_odBoxOk 1
      ⟨271, 287, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_5 :
    b4_10babb_odBoxOk 1
      ⟨287, 303, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_6 :
    b4_10babb_odBoxOk 1
      ⟨303, 319, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_7 :
    b4_10babb_odBoxOk 1
      ⟨319, 335, 128, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_8 :
    b4_10babb_odBoxOk 1
      ⟨335, 351, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_9 :
    b4_10babb_odBoxOk 1
      ⟨351, 367, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_10 :
    b4_10babb_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_11 :
    b4_10babb_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_12 :
    b4_10babb_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_13 :
    b4_10babb_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_14 :
    b4_10babb_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_15 :
    b4_10babb_odBoxOk 1
      ⟨447, 463, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_16 :
    b4_10babb_odBoxOk 1
      ⟨463, 479, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_17 :
    b4_10babb_odBoxOk 1
      ⟨479, 495, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_18 :
    b4_10babb_odBoxOk 1
      ⟨495, 511, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_19 :
    b4_10babb_odBoxOk 1
      ⟨511, 527, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_20 :
    b4_10babb_odBoxOk 1
      ⟨527, 543, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_21 :
    b4_10babb_odBoxOk 1
      ⟨543, 559, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_22 :
    b4_10babb_odBoxOk 1
      ⟨559, 575, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_23 :
    b4_10babb_odBoxOk 1
      ⟨575, 591, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_24 :
    b4_10babb_odBoxOk 1
      ⟨591, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_25 :
    b4_10babb_odBoxOk 1
      ⟨607, 615, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_26 :
    b4_10babb_odBoxOk 1
      ⟨615, 623, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_27 :
    b4_10babb_odBoxOk 1
      ⟨623, 631, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_28 :
    b4_10babb_odBoxOk 1
      ⟨631, 639, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_29 :
    b4_10babb_odBoxOk 1
      ⟨639, 647, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_30 :
    b4_10babb_odBoxOk 1
      ⟨647, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_31 :
    b4_10babb_odBoxOk 1
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_32 :
    b4_10babb_odBoxOk 1
      ⟨663, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_33 :
    b4_10babb_odBoxOk 1
      ⟨671, 679, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_34 :
    b4_10babb_odBoxOk 1
      ⟨679, 687, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_35 :
    b4_10babb_odBoxOk 1
      ⟨687, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_36 :
    b4_10babb_odBoxOk 1
      ⟨695, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_37 :
    b4_10babb_odBoxOk 1
      ⟨711, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_38 :
    b4_10babb_odBoxOk 1
      ⟨727, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_39 :
    b4_10babb_odBoxOk 1
      ⟨743, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_40 :
    b4_10babb_odBoxOk 1
      ⟨759, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_41 :
    b4_10babb_odBoxOk 1
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_42 :
    b4_10babb_odBoxOk 1
      ⟨791, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_43 :
    b4_10babb_odBoxOk 1
      ⟨807, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_44 :
    b4_10babb_odBoxOk 1
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_45 :
    b4_10babb_odBoxOk 1
      ⟨839, 855, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_46 :
    b4_10babb_odBoxOk 1
      ⟨855, 887, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_47 :
    b4_10babb_odBoxOk 1
      ⟨887, 919, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_48 :
    b4_10babb_odBoxOk 1
      ⟨919, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_49 :
    b4_10babb_odBoxOk 1
      ⟨951, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_50 :
    b4_10babb_odBoxOk 1
      ⟨983, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_51 :
    b4_10babb_odBoxOk 1
      ⟨1015, 1047, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_52 :
    b4_10babb_odBoxOk 1
      ⟨1047, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_53 :
    b4_10babb_odBoxOk 1
      ⟨1079, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_54 :
    b4_10babb_odBoxOk 1
      ⟨1111, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_55 :
    b4_10babb_odBoxOk 1
      ⟨1143, 1175, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_56 :
    b4_10babb_odBoxOk 1
      ⟨1175, 1207, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_57 :
    b4_10babb_odBoxOk 1
      ⟨1207, 1239, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_58 :
    b4_10babb_odBoxOk 1
      ⟨1239, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_59 :
    b4_10babb_odBoxOk 1
      ⟨1271, 1303, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_60 :
    b4_10babb_odBoxOk 1
      ⟨1303, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_61 :
    b4_10babb_odBoxOk 1
      ⟨1335, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_62 :
    b4_10babb_odBoxOk 1
      ⟨1367, 1399, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_63 :
    b4_10babb_odBoxOk 1
      ⟨1399, 1431, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_64 :
    b4_10babb_odBoxOk 1
      ⟨1431, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_65 :
    b4_10babb_odBoxOk 1
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_66 :
    b4_10babb_odBoxOk 1
      ⟨1495, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_67 :
    b4_10babb_odBoxOk 1
      ⟨1527, 1559, 128, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_68 :
    b4_10babb_odBoxOk 1
      ⟨1559, 1591, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_69 :
    b4_10babb_odBoxOk 1
      ⟨1591, 1655, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_70 :
    b4_10babb_odBoxOk 1
      ⟨1655, 1719, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_71 :
    b4_10babb_odBoxOk 1
      ⟨1719, 1783, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_72 :
    b4_10babb_odBoxOk 1
      ⟨1783, 1847, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_73 :
    b4_10babb_odBoxOk 1
      ⟨1847, 1911, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_74 :
    b4_10babb_odBoxOk 1
      ⟨1911, 1975, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_75 :
    b4_10babb_odBoxOk 1
      ⟨1975, 2039, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_76 :
    b4_10babb_odBoxOk 1
      ⟨2039, 2103, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_77 :
    b4_10babb_odBoxOk 1
      ⟨2103, 2167, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_78 :
    b4_10babb_odBoxOk 1
      ⟨2167, 2231, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_79 :
    b4_10babb_odBoxOk 1
      ⟨2231, 2295, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_80 :
    b4_10babb_odBoxOk 1
      ⟨2295, 2423, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_81 :
    b4_10babb_odBoxOk 1
      ⟨2423, 2551, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_82 :
    b4_10babb_odBoxOk 1
      ⟨2551, 2679, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_83 :
    b4_10babb_odBoxOk 1
      ⟨2679, 2807, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_84 :
    b4_10babb_odBoxOk 1
      ⟨2807, 2935, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_85 :
    b4_10babb_odBoxOk 1
      ⟨2935, 3063, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_86 :
    b4_10babb_odBoxOk 1
      ⟨3063, 3191, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_87 :
    b4_10babb_odBoxOk 1
      ⟨3191, 3319, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_88 :
    b4_10babb_odBoxOk 1
      ⟨3319, 3447, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_89 :
    b4_10babb_odBoxOk 1
      ⟨3447, 3575, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_90 :
    b4_10babb_odBoxOk 1
      ⟨3575, 3831, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_91 :
    b4_10babb_odBoxOk 1
      ⟨3831, 4087, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_92 :
    b4_10babb_odBoxOk 1
      ⟨4087, 4343, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_93 :
    b4_10babb_odBoxOk 1
      ⟨4343, 4599, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_94 :
    b4_10babb_odBoxOk 1
      ⟨4599, 4855, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_95 :
    b4_10babb_odBoxOk 1
      ⟨4855, 5111, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_96 :
    b4_10babb_odBoxOk 1
      ⟨5111, 5367, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_97 :
    b4_10babb_odBoxOk 1
      ⟨5367, 5623, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_98 :
    b4_10babb_odBoxOk 1
      ⟨5623, 5879, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_99 :
    b4_10babb_odBoxOk 1
      ⟨5879, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_pPos b4_10babb_pNeg b4_10babb_pPosCol b4_10babb_pNegCol
      10347 10354 27475 27500 20000 1
      48 1
      1303 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_pPos b4_10babb_pNeg b4_10babb_pPosCol b4_10babb_pNegCol
      10347 10354 27475 27500 20000 1
      48 1
      2 1 (b4_10babb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_59 <|
  hr
private theorem b4_10babb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_pPos b4_10babb_pNeg b4_10babb_pPosCol b4_10babb_pNegCol
      10347 10354 27475 27500 20000 1
      48 1
      1303 128 b4_10babb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babb_od1_99 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_pPos b4_10babb_pNeg b4_10babb_pPosCol b4_10babb_pNegCol
      10347 10354 27475 27500 20000 1
      48 1
      2 1 b4_10babb_od1_boxes = true :=
  b4_10babb_od1_ok_s0 <|
  b4_10babb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
