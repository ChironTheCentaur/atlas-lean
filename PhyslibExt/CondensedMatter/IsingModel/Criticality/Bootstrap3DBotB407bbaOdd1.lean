/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.3575,1.35875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_07bba_od1_0 :
    b4_07bba_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_1 :
    b4_07bba_odBoxOk 1
      ⟨65, 67, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_2 :
    b4_07bba_odBoxOk 1
      ⟨67, 71, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_3 :
    b4_07bba_odBoxOk 1
      ⟨71, 75, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_4 :
    b4_07bba_odBoxOk 1
      ⟨75, 79, 32, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_5 :
    b4_07bba_odBoxOk 1
      ⟨79, 83, 32, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_6 :
    b4_07bba_odBoxOk 1
      ⟨83, 87, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_7 :
    b4_07bba_odBoxOk 1
      ⟨87, 91, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_8 :
    b4_07bba_odBoxOk 1
      ⟨91, 95, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_9 :
    b4_07bba_odBoxOk 1
      ⟨95, 99, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_10 :
    b4_07bba_odBoxOk 1
      ⟨99, 103, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_11 :
    b4_07bba_odBoxOk 1
      ⟨103, 107, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_12 :
    b4_07bba_odBoxOk 1
      ⟨107, 111, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_13 :
    b4_07bba_odBoxOk 1
      ⟨111, 115, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_14 :
    b4_07bba_odBoxOk 1
      ⟨115, 119, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_15 :
    b4_07bba_odBoxOk 1
      ⟨119, 123, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_16 :
    b4_07bba_odBoxOk 1
      ⟨123, 127, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_17 :
    b4_07bba_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_18 :
    b4_07bba_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_19 :
    b4_07bba_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_20 :
    b4_07bba_odBoxOk 1
      ⟨139, 143, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_21 :
    b4_07bba_odBoxOk 1
      ⟨143, 147, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_22 :
    b4_07bba_odBoxOk 1
      ⟨147, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_23 :
    b4_07bba_odBoxOk 1
      ⟨151, 153, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_24 :
    b4_07bba_odBoxOk 1
      ⟨153, 155, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_25 :
    b4_07bba_odBoxOk 1
      ⟨155, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_26 :
    b4_07bba_odBoxOk 1
      ⟨157, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_27 :
    b4_07bba_odBoxOk 1
      ⟨159, 161, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_28 :
    b4_07bba_odBoxOk 1
      ⟨161, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_29 :
    b4_07bba_odBoxOk 1
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_30 :
    b4_07bba_odBoxOk 1
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_31 :
    b4_07bba_odBoxOk 1
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_32 :
    b4_07bba_odBoxOk 1
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_33 :
    b4_07bba_odBoxOk 1
      ⟨171, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_34 :
    b4_07bba_odBoxOk 1
      ⟨175, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_35 :
    b4_07bba_odBoxOk 1
      ⟨179, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_36 :
    b4_07bba_odBoxOk 1
      ⟨183, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_37 :
    b4_07bba_odBoxOk 1
      ⟨187, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_38 :
    b4_07bba_odBoxOk 1
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_39 :
    b4_07bba_odBoxOk 1
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_40 :
    b4_07bba_odBoxOk 1
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_41 :
    b4_07bba_odBoxOk 1
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_42 :
    b4_07bba_odBoxOk 1
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_43 :
    b4_07bba_odBoxOk 1
      ⟨211, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_44 :
    b4_07bba_odBoxOk 1
      ⟨219, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_45 :
    b4_07bba_odBoxOk 1
      ⟨227, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_46 :
    b4_07bba_odBoxOk 1
      ⟨235, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_47 :
    b4_07bba_odBoxOk 1
      ⟨243, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_48 :
    b4_07bba_odBoxOk 1
      ⟨251, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_49 :
    b4_07bba_odBoxOk 1
      ⟨259, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_50 :
    b4_07bba_odBoxOk 1
      ⟨267, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_51 :
    b4_07bba_odBoxOk 1
      ⟨275, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_52 :
    b4_07bba_odBoxOk 1
      ⟨283, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_53 :
    b4_07bba_odBoxOk 1
      ⟨291, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_54 :
    b4_07bba_odBoxOk 1
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_55 :
    b4_07bba_odBoxOk 1
      ⟨307, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_56 :
    b4_07bba_odBoxOk 1
      ⟨315, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_57 :
    b4_07bba_odBoxOk 1
      ⟨323, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_58 :
    b4_07bba_odBoxOk 1
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_59 :
    b4_07bba_odBoxOk 1
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_60 :
    b4_07bba_odBoxOk 1
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_61 :
    b4_07bba_odBoxOk 1
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_62 :
    b4_07bba_odBoxOk 1
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_63 :
    b4_07bba_odBoxOk 1
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_64 :
    b4_07bba_odBoxOk 1
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_65 :
    b4_07bba_odBoxOk 1
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_66 :
    b4_07bba_odBoxOk 1
      ⟨395, 411, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_67 :
    b4_07bba_odBoxOk 1
      ⟨411, 427, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_68 :
    b4_07bba_odBoxOk 1
      ⟨427, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_69 :
    b4_07bba_odBoxOk 1
      ⟨443, 459, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_70 :
    b4_07bba_odBoxOk 1
      ⟨459, 475, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_71 :
    b4_07bba_odBoxOk 1
      ⟨475, 491, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_72 :
    b4_07bba_odBoxOk 1
      ⟨491, 507, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_73 :
    b4_07bba_odBoxOk 1
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_74 :
    b4_07bba_odBoxOk 1
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_75 :
    b4_07bba_odBoxOk 1
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_76 :
    b4_07bba_odBoxOk 1
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_77 :
    b4_07bba_odBoxOk 1
      ⟨571, 603, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_78 :
    b4_07bba_odBoxOk 1
      ⟨603, 635, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_79 :
    b4_07bba_odBoxOk 1
      ⟨635, 667, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_80 :
    b4_07bba_odBoxOk 1
      ⟨667, 699, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_81 :
    b4_07bba_odBoxOk 1
      ⟨699, 731, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_82 :
    b4_07bba_odBoxOk 1
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_83 :
    b4_07bba_odBoxOk 1
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_84 :
    b4_07bba_odBoxOk 1
      ⟨795, 827, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_85 :
    b4_07bba_odBoxOk 1
      ⟨827, 859, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_86 :
    b4_07bba_odBoxOk 1
      ⟨859, 891, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_87 :
    b4_07bba_odBoxOk 1
      ⟨891, 955, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_88 :
    b4_07bba_odBoxOk 1
      ⟨955, 1019, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_89 :
    b4_07bba_odBoxOk 1
      ⟨1019, 1083, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_90 :
    b4_07bba_odBoxOk 1
      ⟨1083, 1147, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_91 :
    b4_07bba_odBoxOk 1
      ⟨1147, 1211, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_92 :
    b4_07bba_odBoxOk 1
      ⟨1211, 1275, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_93 :
    b4_07bba_odBoxOk 1
      ⟨1275, 1339, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_94 :
    b4_07bba_odBoxOk 1
      ⟨1339, 1403, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_95 :
    b4_07bba_odBoxOk 1
      ⟨1403, 1467, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_96 :
    b4_07bba_odBoxOk 1
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07bba_pPos b4_07bba_pNeg b4_07bba_pPosCol b4_07bba_pNegCol
      10354 10368 27150 27175 20000 1
      48 1
      347 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07bba_pPos b4_07bba_pNeg b4_07bba_pPosCol b4_07bba_pNegCol
      10354 10368 27150 27175 20000 1
      48 1
      2 1 (b4_07bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_59 <|
  hr
private theorem b4_07bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07bba_pPos b4_07bba_pNeg b4_07bba_pPosCol b4_07bba_pNegCol
      10354 10368 27150 27175 20000 1
      48 1
      347 32 b4_07bba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07bba_od1_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_07bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07bba_pPos b4_07bba_pNeg b4_07bba_pPosCol b4_07bba_pNegCol
      10354 10368 27150 27175 20000 1
      48 1
      2 1 b4_07bba_od1_boxes = true :=
  b4_07bba_od1_ok_s0 <|
  b4_07bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
