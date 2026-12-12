/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29bbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.25875,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_29bbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_29bbbb_od4_0 :
    m7a_29bbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_1 :
    m7a_29bbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_2 :
    m7a_29bbbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_3 :
    m7a_29bbbb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_4 :
    m7a_29bbbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_5 :
    m7a_29bbbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_6 :
    m7a_29bbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_7 :
    m7a_29bbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_8 :
    m7a_29bbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_9 :
    m7a_29bbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_10 :
    m7a_29bbbb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_11 :
    m7a_29bbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_12 :
    m7a_29bbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_13 :
    m7a_29bbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_14 :
    m7a_29bbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_15 :
    m7a_29bbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_16 :
    m7a_29bbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_17 :
    m7a_29bbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_18 :
    m7a_29bbbb_odBoxOk 4
      ⟨191, 192, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_19 :
    m7a_29bbbb_odBoxOk 4
      ⟨192, 193, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_20 :
    m7a_29bbbb_odBoxOk 4
      ⟨193, 195, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_21 :
    m7a_29bbbb_odBoxOk 4
      ⟨195, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_22 :
    m7a_29bbbb_odBoxOk 4
      ⟨197, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_23 :
    m7a_29bbbb_odBoxOk 4
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_24 :
    m7a_29bbbb_odBoxOk 4
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_25 :
    m7a_29bbbb_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_26 :
    m7a_29bbbb_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_27 :
    m7a_29bbbb_odBoxOk 4
      ⟨207, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_28 :
    m7a_29bbbb_odBoxOk 4
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_29 :
    m7a_29bbbb_odBoxOk 4
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_30 :
    m7a_29bbbb_odBoxOk 4
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_31 :
    m7a_29bbbb_odBoxOk 4
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_32 :
    m7a_29bbbb_odBoxOk 4
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_33 :
    m7a_29bbbb_odBoxOk 4
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_34 :
    m7a_29bbbb_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_35 :
    m7a_29bbbb_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_36 :
    m7a_29bbbb_odBoxOk 4
      ⟨243, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_37 :
    m7a_29bbbb_odBoxOk 4
      ⟨251, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_38 :
    m7a_29bbbb_odBoxOk 4
      ⟨259, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_39 :
    m7a_29bbbb_odBoxOk 4
      ⟨267, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_40 :
    m7a_29bbbb_odBoxOk 4
      ⟨275, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_41 :
    m7a_29bbbb_odBoxOk 4
      ⟨283, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_42 :
    m7a_29bbbb_odBoxOk 4
      ⟨291, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_43 :
    m7a_29bbbb_odBoxOk 4
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_44 :
    m7a_29bbbb_odBoxOk 4
      ⟨307, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_45 :
    m7a_29bbbb_odBoxOk 4
      ⟨315, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_46 :
    m7a_29bbbb_odBoxOk 4
      ⟨323, 331, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_47 :
    m7a_29bbbb_odBoxOk 4
      ⟨331, 339, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_48 :
    m7a_29bbbb_odBoxOk 4
      ⟨339, 347, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_49 :
    m7a_29bbbb_odBoxOk 4
      ⟨347, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_50 :
    m7a_29bbbb_odBoxOk 4
      ⟨355, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_51 :
    m7a_29bbbb_odBoxOk 4
      ⟨371, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_52 :
    m7a_29bbbb_odBoxOk 4
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_53 :
    m7a_29bbbb_odBoxOk 4
      ⟨403, 419, 32, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_54 :
    m7a_29bbbb_odBoxOk 4
      ⟨419, 435, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_55 :
    m7a_29bbbb_odBoxOk 4
      ⟨435, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_56 :
    m7a_29bbbb_odBoxOk 4
      ⟨451, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_57 :
    m7a_29bbbb_odBoxOk 4
      ⟨467, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_58 :
    m7a_29bbbb_odBoxOk 4
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_59 :
    m7a_29bbbb_odBoxOk 4
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_60 :
    m7a_29bbbb_odBoxOk 4
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_61 :
    m7a_29bbbb_odBoxOk 4
      ⟨531, 547, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_62 :
    m7a_29bbbb_odBoxOk 4
      ⟨547, 579, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_63 :
    m7a_29bbbb_odBoxOk 4
      ⟨579, 611, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_64 :
    m7a_29bbbb_odBoxOk 4
      ⟨611, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_65 :
    m7a_29bbbb_odBoxOk 4
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_66 :
    m7a_29bbbb_odBoxOk 4
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_67 :
    m7a_29bbbb_odBoxOk 4
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_68 :
    m7a_29bbbb_odBoxOk 4
      ⟨739, 771, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_69 :
    m7a_29bbbb_odBoxOk 4
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_70 :
    m7a_29bbbb_odBoxOk 4
      ⟨803, 835, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_71 :
    m7a_29bbbb_odBoxOk 4
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_72 :
    m7a_29bbbb_odBoxOk 4
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_73 :
    m7a_29bbbb_odBoxOk 4
      ⟨899, 963, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_74 :
    m7a_29bbbb_odBoxOk 4
      ⟨963, 1027, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_75 :
    m7a_29bbbb_odBoxOk 4
      ⟨1027, 1091, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_76 :
    m7a_29bbbb_odBoxOk 4
      ⟨1091, 1155, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_77 :
    m7a_29bbbb_odBoxOk 4
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_78 :
    m7a_29bbbb_odBoxOk 4
      ⟨1219, 1283, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_79 :
    m7a_29bbbb_odBoxOk 4
      ⟨1283, 1347, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_80 :
    m7a_29bbbb_odBoxOk 4
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_81 :
    m7a_29bbbb_odBoxOk 4
      ⟨2822, 2947, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_82 :
    m7a_29bbbb_odBoxOk 4
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29bbbb_pPos m7a_29bbbb_pNeg m7a_29bbbb_pPosCol m7a_29bbbb_pNegCol
      4117 4120 10070 10080 8000 4
      48 1
      515 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29bbbb_pPos m7a_29bbbb_pNeg m7a_29bbbb_pPosCol m7a_29bbbb_pNegCol
      4117 4120 10070 10080 8000 4
      48 1
      5 1 (m7a_29bbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_59 <|
  hr
private theorem m7a_29bbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29bbbb_pPos m7a_29bbbb_pNeg m7a_29bbbb_pPosCol m7a_29bbbb_pNegCol
      4117 4120 10070 10080 8000 4
      48 1
      515 32 m7a_29bbbb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29bbbb_od4_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_29bbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29bbbb_pPos m7a_29bbbb_pNeg m7a_29bbbb_pPosCol m7a_29bbbb_pNegCol
      4117 4120 10070 10080 8000 4
      48 1
      5 1 m7a_29bbbb_od4_boxes = true :=
  m7a_29bbbb_od4_ok_s0 <|
  m7a_29bbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
