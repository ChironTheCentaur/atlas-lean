/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51125,0.512]x[1.2425,1.24375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m5b_18bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bba_od6_0 :
    m5b_18bba_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_1 :
    m5b_18bba_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_2 :
    m5b_18bba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_3 :
    m5b_18bba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_4 :
    m5b_18bba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_5 :
    m5b_18bba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_6 :
    m5b_18bba_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_7 :
    m5b_18bba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_8 :
    m5b_18bba_odBoxOk 6
      ⟨241, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_9 :
    m5b_18bba_odBoxOk 6
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_10 :
    m5b_18bba_odBoxOk 6
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_11 :
    m5b_18bba_odBoxOk 6
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_12 :
    m5b_18bba_odBoxOk 6
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_13 :
    m5b_18bba_odBoxOk 6
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_14 :
    m5b_18bba_odBoxOk 6
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_15 :
    m5b_18bba_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_16 :
    m5b_18bba_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_17 :
    m5b_18bba_odBoxOk 6
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_18 :
    m5b_18bba_odBoxOk 6
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_19 :
    m5b_18bba_odBoxOk 6
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_20 :
    m5b_18bba_odBoxOk 6
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_21 :
    m5b_18bba_odBoxOk 6
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_22 :
    m5b_18bba_odBoxOk 6
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_23 :
    m5b_18bba_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_24 :
    m5b_18bba_odBoxOk 6
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_25 :
    m5b_18bba_odBoxOk 6
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_26 :
    m5b_18bba_odBoxOk 6
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_27 :
    m5b_18bba_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_28 :
    m5b_18bba_odBoxOk 6
      ⟨303, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_29 :
    m5b_18bba_odBoxOk 6
      ⟨307, 311, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_30 :
    m5b_18bba_odBoxOk 6
      ⟨311, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_31 :
    m5b_18bba_odBoxOk 6
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_32 :
    m5b_18bba_odBoxOk 6
      ⟨319, 327, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_33 :
    m5b_18bba_odBoxOk 6
      ⟨327, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_34 :
    m5b_18bba_odBoxOk 6
      ⟨335, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_35 :
    m5b_18bba_odBoxOk 6
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_36 :
    m5b_18bba_odBoxOk 6
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_37 :
    m5b_18bba_odBoxOk 6
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_38 :
    m5b_18bba_odBoxOk 6
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_39 :
    m5b_18bba_odBoxOk 6
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_40 :
    m5b_18bba_odBoxOk 6
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_41 :
    m5b_18bba_odBoxOk 6
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_42 :
    m5b_18bba_odBoxOk 6
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_43 :
    m5b_18bba_odBoxOk 6
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_44 :
    m5b_18bba_odBoxOk 6
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_45 :
    m5b_18bba_odBoxOk 6
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_46 :
    m5b_18bba_odBoxOk 6
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_47 :
    m5b_18bba_odBoxOk 6
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_48 :
    m5b_18bba_odBoxOk 6
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_49 :
    m5b_18bba_odBoxOk 6
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_50 :
    m5b_18bba_odBoxOk 6
      ⟨463, 479, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_51 :
    m5b_18bba_odBoxOk 6
      ⟨479, 495, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_52 :
    m5b_18bba_odBoxOk 6
      ⟨495, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_53 :
    m5b_18bba_odBoxOk 6
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_54 :
    m5b_18bba_odBoxOk 6
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_55 :
    m5b_18bba_odBoxOk 6
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_56 :
    m5b_18bba_odBoxOk 6
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_57 :
    m5b_18bba_odBoxOk 6
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_58 :
    m5b_18bba_odBoxOk 6
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_59 :
    m5b_18bba_odBoxOk 6
      ⟨607, 639, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_60 :
    m5b_18bba_odBoxOk 6
      ⟨639, 671, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_61 :
    m5b_18bba_odBoxOk 6
      ⟨671, 703, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_62 :
    m5b_18bba_odBoxOk 6
      ⟨703, 735, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_63 :
    m5b_18bba_odBoxOk 6
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_64 :
    m5b_18bba_odBoxOk 6
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_65 :
    m5b_18bba_odBoxOk 6
      ⟨799, 831, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_66 :
    m5b_18bba_odBoxOk 6
      ⟨831, 863, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_67 :
    m5b_18bba_odBoxOk 6
      ⟨863, 895, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_68 :
    m5b_18bba_odBoxOk 6
      ⟨895, 959, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_69 :
    m5b_18bba_odBoxOk 6
      ⟨959, 1023, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_70 :
    m5b_18bba_odBoxOk 6
      ⟨1023, 1087, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_71 :
    m5b_18bba_odBoxOk 6
      ⟨1087, 1151, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_72 :
    m5b_18bba_odBoxOk 6
      ⟨1151, 1215, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_73 :
    m5b_18bba_odBoxOk 6
      ⟨1215, 1279, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_74 :
    m5b_18bba_odBoxOk 6
      ⟨1279, 1343, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_75 :
    m5b_18bba_odBoxOk 6
      ⟨1343, 1407, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_76 :
    m5b_18bba_odBoxOk 6
      ⟨1407, 1471, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od6_77 :
    m5b_18bba_odBoxOk 6
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 6
      48 1 7 1 m5b_18bba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od6_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
