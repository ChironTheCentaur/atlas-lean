/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03aCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.218,1.221]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3a_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_03a_od2_0 :
    b3a_03a_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_1 :
    b3a_03a_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_2 :
    b3a_03a_odBoxOk 2
      ⟨50, 51, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_3 :
    b3a_03a_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_4 :
    b3a_03a_odBoxOk 2
      ⟨103, 104, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_5 :
    b3a_03a_odBoxOk 2
      ⟨208, 209, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_6 :
    b3a_03a_odBoxOk 2
      ⟨209, 210, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_7 :
    b3a_03a_odBoxOk 2
      ⟨420, 421, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_8 :
    b3a_03a_odBoxOk 2
      ⟨421, 423, 128, 45, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_9 :
    b3a_03a_odBoxOk 2
      ⟨423, 425, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_10 :
    b3a_03a_odBoxOk 2
      ⟨425, 427, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_11 :
    b3a_03a_odBoxOk 2
      ⟨427, 431, 128, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_12 :
    b3a_03a_odBoxOk 2
      ⟨431, 435, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_13 :
    b3a_03a_odBoxOk 2
      ⟨435, 439, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_14 :
    b3a_03a_odBoxOk 2
      ⟨439, 447, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_15 :
    b3a_03a_odBoxOk 2
      ⟨447, 455, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_16 :
    b3a_03a_odBoxOk 2
      ⟨455, 459, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_17 :
    b3a_03a_odBoxOk 2
      ⟨459, 463, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_18 :
    b3a_03a_odBoxOk 2
      ⟨463, 471, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_19 :
    b3a_03a_odBoxOk 2
      ⟨471, 479, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_20 :
    b3a_03a_odBoxOk 2
      ⟨479, 487, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_21 :
    b3a_03a_odBoxOk 2
      ⟨487, 495, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_22 :
    b3a_03a_odBoxOk 2
      ⟨495, 503, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_23 :
    b3a_03a_odBoxOk 2
      ⟨503, 511, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_24 :
    b3a_03a_odBoxOk 2
      ⟨511, 519, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_25 :
    b3a_03a_odBoxOk 2
      ⟨519, 527, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_26 :
    b3a_03a_odBoxOk 2
      ⟨527, 535, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_27 :
    b3a_03a_odBoxOk 2
      ⟨535, 543, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_28 :
    b3a_03a_odBoxOk 2
      ⟨543, 551, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_29 :
    b3a_03a_odBoxOk 2
      ⟨551, 559, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_30 :
    b3a_03a_odBoxOk 2
      ⟨559, 567, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_31 :
    b3a_03a_odBoxOk 2
      ⟨567, 575, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_32 :
    b3a_03a_odBoxOk 2
      ⟨575, 583, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_33 :
    b3a_03a_odBoxOk 2
      ⟨583, 591, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_34 :
    b3a_03a_odBoxOk 2
      ⟨591, 599, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_35 :
    b3a_03a_odBoxOk 2
      ⟨599, 607, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_36 :
    b3a_03a_odBoxOk 2
      ⟨607, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_37 :
    b3a_03a_odBoxOk 2
      ⟨615, 623, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_38 :
    b3a_03a_odBoxOk 2
      ⟨623, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_39 :
    b3a_03a_odBoxOk 2
      ⟨631, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_40 :
    b3a_03a_odBoxOk 2
      ⟨639, 647, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_41 :
    b3a_03a_odBoxOk 2
      ⟨647, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_42 :
    b3a_03a_odBoxOk 2
      ⟨655, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_43 :
    b3a_03a_odBoxOk 2
      ⟨663, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_44 :
    b3a_03a_odBoxOk 2
      ⟨671, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_45 :
    b3a_03a_odBoxOk 2
      ⟨679, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_46 :
    b3a_03a_odBoxOk 2
      ⟨687, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_47 :
    b3a_03a_odBoxOk 2
      ⟨695, 703, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_48 :
    b3a_03a_odBoxOk 2
      ⟨703, 711, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_49 :
    b3a_03a_odBoxOk 2
      ⟨711, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_50 :
    b3a_03a_odBoxOk 2
      ⟨727, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_51 :
    b3a_03a_odBoxOk 2
      ⟨743, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_52 :
    b3a_03a_odBoxOk 2
      ⟨759, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_53 :
    b3a_03a_odBoxOk 2
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_54 :
    b3a_03a_odBoxOk 2
      ⟨791, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_55 :
    b3a_03a_odBoxOk 2
      ⟨807, 823, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_56 :
    b3a_03a_odBoxOk 2
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_57 :
    b3a_03a_odBoxOk 2
      ⟨839, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_58 :
    b3a_03a_odBoxOk 2
      ⟨871, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_59 :
    b3a_03a_odBoxOk 2
      ⟨903, 935, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_60 :
    b3a_03a_odBoxOk 2
      ⟨935, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_61 :
    b3a_03a_odBoxOk 2
      ⟨967, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_62 :
    b3a_03a_odBoxOk 2
      ⟨999, 1031, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_63 :
    b3a_03a_odBoxOk 2
      ⟨1031, 1063, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_64 :
    b3a_03a_odBoxOk 2
      ⟨1063, 1095, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_65 :
    b3a_03a_odBoxOk 2
      ⟨1095, 1127, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_66 :
    b3a_03a_odBoxOk 2
      ⟨1127, 1159, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_67 :
    b3a_03a_odBoxOk 2
      ⟨1159, 1191, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_68 :
    b3a_03a_odBoxOk 2
      ⟨1191, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_69 :
    b3a_03a_odBoxOk 2
      ⟨1255, 1319, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_70 :
    b3a_03a_odBoxOk 2
      ⟨1319, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_71 :
    b3a_03a_odBoxOk 2
      ⟨1383, 1447, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_72 :
    b3a_03a_odBoxOk 2
      ⟨1447, 1511, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_73 :
    b3a_03a_odBoxOk 2
      ⟨1511, 1575, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_74 :
    b3a_03a_odBoxOk 2
      ⟨1575, 1639, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_75 :
    b3a_03a_odBoxOk 2
      ⟨1639, 1703, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_76 :
    b3a_03a_odBoxOk 2
      ⟨1703, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_77 :
    b3a_03a_odBoxOk 2
      ⟨1767, 1831, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_78 :
    b3a_03a_odBoxOk 2
      ⟨1831, 1895, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_79 :
    b3a_03a_odBoxOk 2
      ⟨1895, 2023, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_80 :
    b3a_03a_odBoxOk 2
      ⟨2023, 2151, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_81 :
    b3a_03a_odBoxOk 2
      ⟨2151, 2279, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_82 :
    b3a_03a_odBoxOk 2
      ⟨2279, 2407, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_83 :
    b3a_03a_odBoxOk 2
      ⟨2407, 2535, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_84 :
    b3a_03a_odBoxOk 2
      ⟨2535, 2663, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_85 :
    b3a_03a_odBoxOk 2
      ⟨2663, 2791, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_86 :
    b3a_03a_odBoxOk 2
      ⟨2791, 2919, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_87 :
    b3a_03a_odBoxOk 2
      ⟨2919, 3047, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_88 :
    b3a_03a_odBoxOk 2
      ⟨3047, 3303, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_89 :
    b3a_03a_odBoxOk 2
      ⟨3303, 3559, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_90 :
    b3a_03a_odBoxOk 2
      ⟨3559, 3815, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_91 :
    b3a_03a_odBoxOk 2
      ⟨3815, 4071, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_92 :
    b3a_03a_odBoxOk 2
      ⟨4071, 4327, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_93 :
    b3a_03a_odBoxOk 2
      ⟨4327, 4583, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_94 :
    b3a_03a_odBoxOk 2
      ⟨4583, 4839, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_95 :
    b3a_03a_odBoxOk 2
      ⟨4839, 5095, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_96 :
    b3a_03a_odBoxOk 2
      ⟨5095, 5351, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_97 :
    b3a_03a_odBoxOk 2
      ⟨5351, 5863, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_98 :
    b3a_03a_odBoxOk 2
      ⟨5863, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03a_pPos b3a_03a_pNeg b3a_03a_pPosCol b3a_03a_pNegCol
      2585 2592 6090 6105 5000 2
      48 1
      935 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03a_pPos b3a_03a_pNeg b3a_03a_pPosCol b3a_03a_pNegCol
      2585 2592 6090 6105 5000 2
      48 1
      3 1 (b3a_03a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_59 <|
  hr
private theorem b3a_03a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03a_pPos b3a_03a_pNeg b3a_03a_pPosCol b3a_03a_pNegCol
      2585 2592 6090 6105 5000 2
      48 1
      935 128 b3a_03a_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03a_od2_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_03a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03a_pPos b3a_03a_pNeg b3a_03a_pPosCol b3a_03a_pNegCol
      2585 2592 6090 6105 5000 2
      48 1
      3 1 b3a_03a_od2_boxes = true :=
  b3a_03a_od2_ok_s0 <|
  b3a_03a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
