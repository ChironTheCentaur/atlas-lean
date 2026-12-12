/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08baCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.251,1.2525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3a_08ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_08ba_od2_0 :
    b3a_08ba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_1 :
    b3a_08ba_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_2 :
    b3a_08ba_odBoxOk 2
      ⟨50, 51, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_3 :
    b3a_08ba_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_4 :
    b3a_08ba_odBoxOk 2
      ⟨103, 104, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_5 :
    b3a_08ba_odBoxOk 2
      ⟨208, 209, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_6 :
    b3a_08ba_odBoxOk 2
      ⟨209, 210, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_7 :
    b3a_08ba_odBoxOk 2
      ⟨210, 211, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_8 :
    b3a_08ba_odBoxOk 2
      ⟨211, 212, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_9 :
    b3a_08ba_odBoxOk 2
      ⟨212, 213, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_10 :
    b3a_08ba_odBoxOk 2
      ⟨213, 215, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_11 :
    b3a_08ba_odBoxOk 2
      ⟨215, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_12 :
    b3a_08ba_odBoxOk 2
      ⟨217, 219, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_13 :
    b3a_08ba_odBoxOk 2
      ⟨219, 223, 64, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_14 :
    b3a_08ba_odBoxOk 2
      ⟨223, 227, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_15 :
    b3a_08ba_odBoxOk 2
      ⟨227, 229, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_16 :
    b3a_08ba_odBoxOk 2
      ⟨229, 231, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_17 :
    b3a_08ba_odBoxOk 2
      ⟨231, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_18 :
    b3a_08ba_odBoxOk 2
      ⟨235, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_19 :
    b3a_08ba_odBoxOk 2
      ⟨239, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_20 :
    b3a_08ba_odBoxOk 2
      ⟨243, 247, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_21 :
    b3a_08ba_odBoxOk 2
      ⟨247, 251, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_22 :
    b3a_08ba_odBoxOk 2
      ⟨251, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_23 :
    b3a_08ba_odBoxOk 2
      ⟨255, 259, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_24 :
    b3a_08ba_odBoxOk 2
      ⟨259, 263, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_25 :
    b3a_08ba_odBoxOk 2
      ⟨263, 267, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_26 :
    b3a_08ba_odBoxOk 2
      ⟨267, 271, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_27 :
    b3a_08ba_odBoxOk 2
      ⟨271, 275, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_28 :
    b3a_08ba_odBoxOk 2
      ⟨275, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_29 :
    b3a_08ba_odBoxOk 2
      ⟨279, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_30 :
    b3a_08ba_odBoxOk 2
      ⟨283, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_31 :
    b3a_08ba_odBoxOk 2
      ⟨287, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_32 :
    b3a_08ba_odBoxOk 2
      ⟨291, 295, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_33 :
    b3a_08ba_odBoxOk 2
      ⟨295, 299, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_34 :
    b3a_08ba_odBoxOk 2
      ⟨299, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_35 :
    b3a_08ba_odBoxOk 2
      ⟨303, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_36 :
    b3a_08ba_odBoxOk 2
      ⟨307, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_37 :
    b3a_08ba_odBoxOk 2
      ⟨311, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_38 :
    b3a_08ba_odBoxOk 2
      ⟨315, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_39 :
    b3a_08ba_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_40 :
    b3a_08ba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_41 :
    b3a_08ba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_42 :
    b3a_08ba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_43 :
    b3a_08ba_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_44 :
    b3a_08ba_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_45 :
    b3a_08ba_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_46 :
    b3a_08ba_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_47 :
    b3a_08ba_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_48 :
    b3a_08ba_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_49 :
    b3a_08ba_odBoxOk 2
      ⟨339, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_50 :
    b3a_08ba_odBoxOk 2
      ⟨343, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_51 :
    b3a_08ba_odBoxOk 2
      ⟨347, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_52 :
    b3a_08ba_odBoxOk 2
      ⟨351, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_53 :
    b3a_08ba_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_54 :
    b3a_08ba_odBoxOk 2
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_55 :
    b3a_08ba_odBoxOk 2
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_56 :
    b3a_08ba_odBoxOk 2
      ⟨367, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_57 :
    b3a_08ba_odBoxOk 2
      ⟨375, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_58 :
    b3a_08ba_odBoxOk 2
      ⟨383, 391, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_59 :
    b3a_08ba_odBoxOk 2
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_60 :
    b3a_08ba_odBoxOk 2
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_61 :
    b3a_08ba_odBoxOk 2
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_62 :
    b3a_08ba_odBoxOk 2
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_63 :
    b3a_08ba_odBoxOk 2
      ⟨423, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_64 :
    b3a_08ba_odBoxOk 2
      ⟨439, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_65 :
    b3a_08ba_odBoxOk 2
      ⟨455, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_66 :
    b3a_08ba_odBoxOk 2
      ⟨471, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_67 :
    b3a_08ba_odBoxOk 2
      ⟨487, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_68 :
    b3a_08ba_odBoxOk 2
      ⟨503, 519, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_69 :
    b3a_08ba_odBoxOk 2
      ⟨519, 535, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_70 :
    b3a_08ba_odBoxOk 2
      ⟨535, 551, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_71 :
    b3a_08ba_odBoxOk 2
      ⟨551, 567, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_72 :
    b3a_08ba_odBoxOk 2
      ⟨567, 583, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_73 :
    b3a_08ba_odBoxOk 2
      ⟨583, 599, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_74 :
    b3a_08ba_odBoxOk 2
      ⟨599, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_75 :
    b3a_08ba_odBoxOk 2
      ⟨631, 663, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_76 :
    b3a_08ba_odBoxOk 2
      ⟨663, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_77 :
    b3a_08ba_odBoxOk 2
      ⟨695, 727, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_78 :
    b3a_08ba_odBoxOk 2
      ⟨727, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_79 :
    b3a_08ba_odBoxOk 2
      ⟨759, 791, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_80 :
    b3a_08ba_odBoxOk 2
      ⟨791, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_81 :
    b3a_08ba_odBoxOk 2
      ⟨823, 855, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_82 :
    b3a_08ba_odBoxOk 2
      ⟨855, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_83 :
    b3a_08ba_odBoxOk 2
      ⟨887, 919, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_84 :
    b3a_08ba_odBoxOk 2
      ⟨919, 951, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_85 :
    b3a_08ba_odBoxOk 2
      ⟨951, 1015, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_86 :
    b3a_08ba_odBoxOk 2
      ⟨1015, 1079, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_87 :
    b3a_08ba_odBoxOk 2
      ⟨1079, 1143, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_88 :
    b3a_08ba_odBoxOk 2
      ⟨1143, 1207, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_89 :
    b3a_08ba_odBoxOk 2
      ⟨1207, 1271, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_90 :
    b3a_08ba_odBoxOk 2
      ⟨1271, 1335, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_91 :
    b3a_08ba_odBoxOk 2
      ⟨1335, 1399, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_92 :
    b3a_08ba_odBoxOk 2
      ⟨1399, 1463, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_93 :
    b3a_08ba_odBoxOk 2
      ⟨1463, 1527, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_94 :
    b3a_08ba_odBoxOk 2
      ⟨1527, 1655, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_95 :
    b3a_08ba_odBoxOk 2
      ⟨1655, 1783, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_96 :
    b3a_08ba_odBoxOk 2
      ⟨1783, 1911, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_97 :
    b3a_08ba_odBoxOk 2
      ⟨1911, 2039, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_98 :
    b3a_08ba_odBoxOk 2
      ⟨2039, 2167, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_99 :
    b3a_08ba_odBoxOk 2
      ⟨2167, 2295, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_100 :
    b3a_08ba_odBoxOk 2
      ⟨2295, 2423, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_101 :
    b3a_08ba_odBoxOk 2
      ⟨2423, 2551, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_102 :
    b3a_08ba_odBoxOk 2
      ⟨2551, 2679, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_103 :
    b3a_08ba_odBoxOk 2
      ⟨2679, 2935, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_104 :
    b3a_08ba_odBoxOk 2
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_pPos b3a_08ba_pNeg b3a_08ba_pPosCol b3a_08ba_pNegCol
      5170 5184 12510 12525 10000 2
      48 1
      399 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_pPos b3a_08ba_pNeg b3a_08ba_pPosCol b3a_08ba_pNegCol
      5170 5184 12510 12525 10000 2
      48 1
      3 1 (b3a_08ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_59 <|
  hr
private theorem b3a_08ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_pPos b3a_08ba_pNeg b3a_08ba_pPosCol b3a_08ba_pNegCol
      5170 5184 12510 12525 10000 2
      48 1
      399 64 b3a_08ba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_od2_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_08ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_pPos b3a_08ba_pNeg b3a_08ba_pPosCol b3a_08ba_pNegCol
      5170 5184 12510 12525 10000 2
      48 1
      3 1 b3a_08ba_od2_boxes = true :=
  b3a_08ba_od2_ok_s0 <|
  b3a_08ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
