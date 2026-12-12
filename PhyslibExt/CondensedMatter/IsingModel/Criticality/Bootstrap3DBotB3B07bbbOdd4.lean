/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.3065,1.308]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3b_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_07bbb_od4_0 :
    b3b_07bbb_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_1 :
    b3b_07bbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_2 :
    b3b_07bbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_3 :
    b3b_07bbb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_4 :
    b3b_07bbb_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_5 :
    b3b_07bbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_6 :
    b3b_07bbb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_7 :
    b3b_07bbb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_8 :
    b3b_07bbb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_9 :
    b3b_07bbb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_10 :
    b3b_07bbb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_11 :
    b3b_07bbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_12 :
    b3b_07bbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_13 :
    b3b_07bbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_14 :
    b3b_07bbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_15 :
    b3b_07bbb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_16 :
    b3b_07bbb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_17 :
    b3b_07bbb_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_18 :
    b3b_07bbb_odBoxOk 4
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_19 :
    b3b_07bbb_odBoxOk 4
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_20 :
    b3b_07bbb_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_21 :
    b3b_07bbb_odBoxOk 4
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_22 :
    b3b_07bbb_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_23 :
    b3b_07bbb_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_24 :
    b3b_07bbb_odBoxOk 4
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_25 :
    b3b_07bbb_odBoxOk 4
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_26 :
    b3b_07bbb_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_27 :
    b3b_07bbb_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_28 :
    b3b_07bbb_odBoxOk 4
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_29 :
    b3b_07bbb_odBoxOk 4
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_30 :
    b3b_07bbb_odBoxOk 4
      ⟨211, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_31 :
    b3b_07bbb_odBoxOk 4
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_32 :
    b3b_07bbb_odBoxOk 4
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_33 :
    b3b_07bbb_odBoxOk 4
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_34 :
    b3b_07bbb_odBoxOk 4
      ⟨227, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_35 :
    b3b_07bbb_odBoxOk 4
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_36 :
    b3b_07bbb_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_37 :
    b3b_07bbb_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_38 :
    b3b_07bbb_odBoxOk 4
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_39 :
    b3b_07bbb_odBoxOk 4
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_40 :
    b3b_07bbb_odBoxOk 4
      ⟨251, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_41 :
    b3b_07bbb_odBoxOk 4
      ⟨259, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_42 :
    b3b_07bbb_odBoxOk 4
      ⟨267, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_43 :
    b3b_07bbb_odBoxOk 4
      ⟨275, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_44 :
    b3b_07bbb_odBoxOk 4
      ⟨283, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_45 :
    b3b_07bbb_odBoxOk 4
      ⟨291, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_46 :
    b3b_07bbb_odBoxOk 4
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_47 :
    b3b_07bbb_odBoxOk 4
      ⟨307, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_48 :
    b3b_07bbb_odBoxOk 4
      ⟨315, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_49 :
    b3b_07bbb_odBoxOk 4
      ⟨323, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_50 :
    b3b_07bbb_odBoxOk 4
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_51 :
    b3b_07bbb_odBoxOk 4
      ⟨339, 347, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_52 :
    b3b_07bbb_odBoxOk 4
      ⟨347, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_53 :
    b3b_07bbb_odBoxOk 4
      ⟨355, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_54 :
    b3b_07bbb_odBoxOk 4
      ⟨371, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_55 :
    b3b_07bbb_odBoxOk 4
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_56 :
    b3b_07bbb_odBoxOk 4
      ⟨403, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_57 :
    b3b_07bbb_odBoxOk 4
      ⟨419, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_58 :
    b3b_07bbb_odBoxOk 4
      ⟨435, 451, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_59 :
    b3b_07bbb_odBoxOk 4
      ⟨451, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_60 :
    b3b_07bbb_odBoxOk 4
      ⟨467, 483, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_61 :
    b3b_07bbb_odBoxOk 4
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_62 :
    b3b_07bbb_odBoxOk 4
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_63 :
    b3b_07bbb_odBoxOk 4
      ⟨515, 547, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_64 :
    b3b_07bbb_odBoxOk 4
      ⟨547, 579, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_65 :
    b3b_07bbb_odBoxOk 4
      ⟨579, 611, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_66 :
    b3b_07bbb_odBoxOk 4
      ⟨611, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_67 :
    b3b_07bbb_odBoxOk 4
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_68 :
    b3b_07bbb_odBoxOk 4
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_69 :
    b3b_07bbb_odBoxOk 4
      ⟨707, 739, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_70 :
    b3b_07bbb_odBoxOk 4
      ⟨739, 771, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_71 :
    b3b_07bbb_odBoxOk 4
      ⟨771, 835, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_72 :
    b3b_07bbb_odBoxOk 4
      ⟨835, 899, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_73 :
    b3b_07bbb_odBoxOk 4
      ⟨899, 963, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_74 :
    b3b_07bbb_odBoxOk 4
      ⟨963, 1027, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_75 :
    b3b_07bbb_odBoxOk 4
      ⟨1027, 1091, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_76 :
    b3b_07bbb_odBoxOk 4
      ⟨1091, 1155, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_77 :
    b3b_07bbb_odBoxOk 4
      ⟨1155, 1219, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_78 :
    b3b_07bbb_odBoxOk 4
      ⟨1219, 1283, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_79 :
    b3b_07bbb_odBoxOk 4
      ⟨1283, 1411, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_80 :
    b3b_07bbb_odBoxOk 4
      ⟨1411, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 4
      48 1
      467 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 4
      48 1
      5 1 (b3b_07bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_59 <|
  hr
private theorem b3b_07bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 4
      48 1
      467 32 b3b_07bbb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od4_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_07bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 4
      48 1
      5 1 b3b_07bbb_od4_boxes = true :=
  b3b_07bbb_od4_ok_s0 <|
  b3b_07bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
