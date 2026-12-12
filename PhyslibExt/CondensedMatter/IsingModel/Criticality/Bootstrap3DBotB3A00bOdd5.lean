/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00bCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.203,1.206]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3a_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_00b_od5_0 :
    b3a_00b_odBoxOk 5
      ⟨48, 49, 8, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_1 :
    b3a_00b_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_2 :
    b3a_00b_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_3 :
    b3a_00b_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_4 :
    b3a_00b_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_5 :
    b3a_00b_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_6 :
    b3a_00b_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_7 :
    b3a_00b_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_8 :
    b3a_00b_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_9 :
    b3a_00b_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_10 :
    b3a_00b_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_11 :
    b3a_00b_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_12 :
    b3a_00b_odBoxOk 5
      ⟨209, 210, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_13 :
    b3a_00b_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_14 :
    b3a_00b_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_15 :
    b3a_00b_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_16 :
    b3a_00b_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_17 :
    b3a_00b_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_18 :
    b3a_00b_odBoxOk 5
      ⟨215, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_19 :
    b3a_00b_odBoxOk 5
      ⟨217, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_20 :
    b3a_00b_odBoxOk 5
      ⟨219, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_21 :
    b3a_00b_odBoxOk 5
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_22 :
    b3a_00b_odBoxOk 5
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_23 :
    b3a_00b_odBoxOk 5
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_24 :
    b3a_00b_odBoxOk 5
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_25 :
    b3a_00b_odBoxOk 5
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_26 :
    b3a_00b_odBoxOk 5
      ⟨231, 233, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_27 :
    b3a_00b_odBoxOk 5
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_28 :
    b3a_00b_odBoxOk 5
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_29 :
    b3a_00b_odBoxOk 5
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_30 :
    b3a_00b_odBoxOk 5
      ⟨239, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_31 :
    b3a_00b_odBoxOk 5
      ⟨243, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_32 :
    b3a_00b_odBoxOk 5
      ⟨247, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_33 :
    b3a_00b_odBoxOk 5
      ⟨251, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_34 :
    b3a_00b_odBoxOk 5
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_35 :
    b3a_00b_odBoxOk 5
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_36 :
    b3a_00b_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_37 :
    b3a_00b_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_38 :
    b3a_00b_odBoxOk 5
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_39 :
    b3a_00b_odBoxOk 5
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_40 :
    b3a_00b_odBoxOk 5
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_41 :
    b3a_00b_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_42 :
    b3a_00b_odBoxOk 5
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_43 :
    b3a_00b_odBoxOk 5
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_44 :
    b3a_00b_odBoxOk 5
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_45 :
    b3a_00b_odBoxOk 5
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_46 :
    b3a_00b_odBoxOk 5
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_47 :
    b3a_00b_odBoxOk 5
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_48 :
    b3a_00b_odBoxOk 5
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_49 :
    b3a_00b_odBoxOk 5
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_50 :
    b3a_00b_odBoxOk 5
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_51 :
    b3a_00b_odBoxOk 5
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_52 :
    b3a_00b_odBoxOk 5
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_53 :
    b3a_00b_odBoxOk 5
      ⟨331, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_54 :
    b3a_00b_odBoxOk 5
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_55 :
    b3a_00b_odBoxOk 5
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_56 :
    b3a_00b_odBoxOk 5
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_57 :
    b3a_00b_odBoxOk 5
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_58 :
    b3a_00b_odBoxOk 5
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_59 :
    b3a_00b_odBoxOk 5
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_60 :
    b3a_00b_odBoxOk 5
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_61 :
    b3a_00b_odBoxOk 5
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_62 :
    b3a_00b_odBoxOk 5
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_63 :
    b3a_00b_odBoxOk 5
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_64 :
    b3a_00b_odBoxOk 5
      ⟨419, 435, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_65 :
    b3a_00b_odBoxOk 5
      ⟨435, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_66 :
    b3a_00b_odBoxOk 5
      ⟨451, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_67 :
    b3a_00b_odBoxOk 5
      ⟨467, 483, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_68 :
    b3a_00b_odBoxOk 5
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_69 :
    b3a_00b_odBoxOk 5
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_70 :
    b3a_00b_odBoxOk 5
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_71 :
    b3a_00b_odBoxOk 5
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_72 :
    b3a_00b_odBoxOk 5
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_73 :
    b3a_00b_odBoxOk 5
      ⟨563, 579, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_74 :
    b3a_00b_odBoxOk 5
      ⟨579, 595, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_75 :
    b3a_00b_odBoxOk 5
      ⟨595, 627, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_76 :
    b3a_00b_odBoxOk 5
      ⟨627, 659, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_77 :
    b3a_00b_odBoxOk 5
      ⟨659, 691, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_78 :
    b3a_00b_odBoxOk 5
      ⟨691, 723, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_79 :
    b3a_00b_odBoxOk 5
      ⟨723, 755, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_80 :
    b3a_00b_odBoxOk 5
      ⟨755, 787, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_81 :
    b3a_00b_odBoxOk 5
      ⟨787, 819, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_82 :
    b3a_00b_odBoxOk 5
      ⟨819, 851, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_83 :
    b3a_00b_odBoxOk 5
      ⟨851, 883, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_84 :
    b3a_00b_odBoxOk 5
      ⟨883, 915, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_85 :
    b3a_00b_odBoxOk 5
      ⟨915, 947, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_86 :
    b3a_00b_odBoxOk 5
      ⟨947, 1011, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_87 :
    b3a_00b_odBoxOk 5
      ⟨1011, 1075, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_88 :
    b3a_00b_odBoxOk 5
      ⟨1075, 1139, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_89 :
    b3a_00b_odBoxOk 5
      ⟨1139, 1203, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_90 :
    b3a_00b_odBoxOk 5
      ⟨1203, 1267, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_91 :
    b3a_00b_odBoxOk 5
      ⟨1267, 1331, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_92 :
    b3a_00b_odBoxOk 5
      ⟨1331, 1395, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_93 :
    b3a_00b_odBoxOk 5
      ⟨1395, 1459, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_94 :
    b3a_00b_odBoxOk 5
      ⟨1459, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00b_pPos b3a_00b_pNeg b3a_00b_pPosCol b3a_00b_pNegCol
      2585 2592 6015 6030 5000 5
      48 1
      387 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00b_pPos b3a_00b_pNeg b3a_00b_pPosCol b3a_00b_pNegCol
      2585 2592 6015 6030 5000 5
      48 1
      6 1 (b3a_00b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_59 <|
  hr
private theorem b3a_00b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00b_pPos b3a_00b_pNeg b3a_00b_pPosCol b3a_00b_pNegCol
      2585 2592 6015 6030 5000 5
      48 1
      387 32 b3a_00b_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od5_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_00b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00b_pPos b3a_00b_pNeg b3a_00b_pPosCol b3a_00b_pNegCol
      2585 2592 6015 6030 5000 5
      48 1
      6 1 b3a_00b_od5_boxes = true :=
  b3a_00b_od5_ok_s0 <|
  b3a_00b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
