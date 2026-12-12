/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_od1_0 :
    b5art5_00bbb_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_1 :
    b5art5_00bbb_odBoxOk 1
      ⟨513, 515, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_2 :
    b5art5_00bbb_odBoxOk 1
      ⟨515, 519, 256, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_3 :
    b5art5_00bbb_odBoxOk 1
      ⟨519, 527, 256, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_4 :
    b5art5_00bbb_odBoxOk 1
      ⟨527, 543, 256, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_5 :
    b5art5_00bbb_odBoxOk 1
      ⟨543, 575, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_6 :
    b5art5_00bbb_odBoxOk 1
      ⟨575, 607, 256, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_7 :
    b5art5_00bbb_odBoxOk 1
      ⟨607, 639, 256, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_8 :
    b5art5_00bbb_odBoxOk 1
      ⟨639, 671, 256, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_9 :
    b5art5_00bbb_odBoxOk 1
      ⟨671, 703, 256, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_10 :
    b5art5_00bbb_odBoxOk 1
      ⟨703, 735, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_11 :
    b5art5_00bbb_odBoxOk 1
      ⟨735, 767, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_12 :
    b5art5_00bbb_odBoxOk 1
      ⟨767, 799, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_13 :
    b5art5_00bbb_odBoxOk 1
      ⟨799, 831, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_14 :
    b5art5_00bbb_odBoxOk 1
      ⟨831, 863, 256, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_15 :
    b5art5_00bbb_odBoxOk 1
      ⟨863, 895, 256, 45, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_16 :
    b5art5_00bbb_odBoxOk 1
      ⟨895, 927, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_17 :
    b5art5_00bbb_odBoxOk 1
      ⟨927, 959, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_18 :
    b5art5_00bbb_odBoxOk 1
      ⟨959, 991, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_19 :
    b5art5_00bbb_odBoxOk 1
      ⟨991, 1023, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_20 :
    b5art5_00bbb_odBoxOk 1
      ⟨1023, 1055, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_21 :
    b5art5_00bbb_odBoxOk 1
      ⟨1055, 1087, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_22 :
    b5art5_00bbb_odBoxOk 1
      ⟨1087, 1119, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_23 :
    b5art5_00bbb_odBoxOk 1
      ⟨1119, 1151, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_24 :
    b5art5_00bbb_odBoxOk 1
      ⟨1151, 1183, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_25 :
    b5art5_00bbb_odBoxOk 1
      ⟨1183, 1215, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_26 :
    b5art5_00bbb_odBoxOk 1
      ⟨1215, 1247, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_27 :
    b5art5_00bbb_odBoxOk 1
      ⟨1247, 1279, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_28 :
    b5art5_00bbb_odBoxOk 1
      ⟨1279, 1311, 256, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_29 :
    b5art5_00bbb_odBoxOk 1
      ⟨1311, 1343, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_30 :
    b5art5_00bbb_odBoxOk 1
      ⟨1343, 1375, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_31 :
    b5art5_00bbb_odBoxOk 1
      ⟨1375, 1407, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_32 :
    b5art5_00bbb_odBoxOk 1
      ⟨1407, 1439, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_33 :
    b5art5_00bbb_odBoxOk 1
      ⟨1439, 1471, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_34 :
    b5art5_00bbb_odBoxOk 1
      ⟨1471, 1535, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_35 :
    b5art5_00bbb_odBoxOk 1
      ⟨1535, 1599, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_36 :
    b5art5_00bbb_odBoxOk 1
      ⟨1599, 1663, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_37 :
    b5art5_00bbb_odBoxOk 1
      ⟨1663, 1727, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_38 :
    b5art5_00bbb_odBoxOk 1
      ⟨1727, 1791, 256, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_39 :
    b5art5_00bbb_odBoxOk 1
      ⟨1791, 1855, 256, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_40 :
    b5art5_00bbb_odBoxOk 1
      ⟨1855, 1919, 256, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_41 :
    b5art5_00bbb_odBoxOk 1
      ⟨1919, 1983, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_42 :
    b5art5_00bbb_odBoxOk 1
      ⟨1983, 2047, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_43 :
    b5art5_00bbb_odBoxOk 1
      ⟨2047, 2111, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_44 :
    b5art5_00bbb_odBoxOk 1
      ⟨2111, 2175, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_45 :
    b5art5_00bbb_odBoxOk 1
      ⟨2175, 2239, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_46 :
    b5art5_00bbb_odBoxOk 1
      ⟨2239, 2303, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_47 :
    b5art5_00bbb_odBoxOk 1
      ⟨2303, 2367, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_48 :
    b5art5_00bbb_odBoxOk 1
      ⟨2367, 2431, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_49 :
    b5art5_00bbb_odBoxOk 1
      ⟨2431, 2495, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_50 :
    b5art5_00bbb_odBoxOk 1
      ⟨2495, 2559, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_51 :
    b5art5_00bbb_odBoxOk 1
      ⟨2559, 2623, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_52 :
    b5art5_00bbb_odBoxOk 1
      ⟨2623, 2687, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_53 :
    b5art5_00bbb_odBoxOk 1
      ⟨2687, 2751, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_54 :
    b5art5_00bbb_odBoxOk 1
      ⟨2751, 2815, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_55 :
    b5art5_00bbb_odBoxOk 1
      ⟨2815, 2879, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_56 :
    b5art5_00bbb_odBoxOk 1
      ⟨2879, 2943, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_57 :
    b5art5_00bbb_odBoxOk 1
      ⟨2943, 3007, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_58 :
    b5art5_00bbb_odBoxOk 1
      ⟨3007, 3071, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_59 :
    b5art5_00bbb_odBoxOk 1
      ⟨3071, 3135, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_60 :
    b5art5_00bbb_odBoxOk 1
      ⟨3135, 3199, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_61 :
    b5art5_00bbb_odBoxOk 1
      ⟨3199, 3263, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_62 :
    b5art5_00bbb_odBoxOk 1
      ⟨3263, 3327, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_63 :
    b5art5_00bbb_odBoxOk 1
      ⟨3327, 3391, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_64 :
    b5art5_00bbb_odBoxOk 1
      ⟨3391, 3455, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_65 :
    b5art5_00bbb_odBoxOk 1
      ⟨3455, 3583, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_66 :
    b5art5_00bbb_odBoxOk 1
      ⟨3583, 3711, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_67 :
    b5art5_00bbb_odBoxOk 1
      ⟨3711, 3839, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_68 :
    b5art5_00bbb_odBoxOk 1
      ⟨3839, 3967, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_69 :
    b5art5_00bbb_odBoxOk 1
      ⟨3967, 4095, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_70 :
    b5art5_00bbb_odBoxOk 1
      ⟨4095, 4223, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_71 :
    b5art5_00bbb_odBoxOk 1
      ⟨4223, 4351, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_72 :
    b5art5_00bbb_odBoxOk 1
      ⟨4351, 4479, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_73 :
    b5art5_00bbb_odBoxOk 1
      ⟨4479, 4607, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_74 :
    b5art5_00bbb_odBoxOk 1
      ⟨4607, 4863, 256, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_75 :
    b5art5_00bbb_odBoxOk 1
      ⟨4863, 5119, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_76 :
    b5art5_00bbb_odBoxOk 1
      ⟨5119, 5375, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_77 :
    b5art5_00bbb_odBoxOk 1
      ⟨5375, 5631, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_78 :
    b5art5_00bbb_odBoxOk 1
      ⟨5631, 5887, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_79 :
    b5art5_00bbb_odBoxOk 1
      ⟨5887, 6143, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_80 :
    b5art5_00bbb_odBoxOk 1
      ⟨6143, 6399, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_81 :
    b5art5_00bbb_odBoxOk 1
      ⟨6399, 6911, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_82 :
    b5art5_00bbb_odBoxOk 1
      ⟨6911, 7423, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_83 :
    b5art5_00bbb_odBoxOk 1
      ⟨7423, 7935, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_84 :
    b5art5_00bbb_odBoxOk 1
      ⟨7935, 8447, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_85 :
    b5art5_00bbb_odBoxOk 1
      ⟨8447, 8959, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_86 :
    b5art5_00bbb_odBoxOk 1
      ⟨8959, 9471, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_87 :
    b5art5_00bbb_odBoxOk 1
      ⟨9471, 9983, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_88 :
    b5art5_00bbb_odBoxOk 1
      ⟨9983, 11007, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_89 :
    b5art5_00bbb_odBoxOk 1
      ⟨11007, 12031, 256, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_90 :
    b5art5_00bbb_odBoxOk 1
      ⟨12031, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 1
      48 1
      3135 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 1
      48 1
      2 1 (b5art5_00bbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_59 <|
  hr
private theorem b5art5_00bbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 1
      48 1
      3135 256 b5art5_00bbb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od1_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 1
      48 1
      2 1 b5art5_00bbb_od1_boxes = true :=
  b5art5_00bbb_od1_ok_s0 <|
  b5art5_00bbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
