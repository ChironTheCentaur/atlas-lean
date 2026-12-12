/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 2 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od2_0 :
    b3a_09bbabb_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_1 :
    b3a_09bbabb_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_2 :
    b3a_09bbabb_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_3 :
    b3a_09bbabb_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_4 :
    b3a_09bbabb_odBoxOk 2
      ⟨103, 104, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_5 :
    b3a_09bbabb_odBoxOk 2
      ⟨208, 209, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_6 :
    b3a_09bbabb_odBoxOk 2
      ⟨209, 210, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_7 :
    b3a_09bbabb_odBoxOk 2
      ⟨210, 211, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_8 :
    b3a_09bbabb_odBoxOk 2
      ⟨211, 212, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_9 :
    b3a_09bbabb_odBoxOk 2
      ⟨212, 213, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_10 :
    b3a_09bbabb_odBoxOk 2
      ⟨213, 215, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_11 :
    b3a_09bbabb_odBoxOk 2
      ⟨215, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_12 :
    b3a_09bbabb_odBoxOk 2
      ⟨217, 219, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_13 :
    b3a_09bbabb_odBoxOk 2
      ⟨219, 223, 64, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_14 :
    b3a_09bbabb_odBoxOk 2
      ⟨223, 227, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_15 :
    b3a_09bbabb_odBoxOk 2
      ⟨227, 229, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_16 :
    b3a_09bbabb_odBoxOk 2
      ⟨229, 231, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_17 :
    b3a_09bbabb_odBoxOk 2
      ⟨231, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_18 :
    b3a_09bbabb_odBoxOk 2
      ⟨235, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_19 :
    b3a_09bbabb_odBoxOk 2
      ⟨239, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_20 :
    b3a_09bbabb_odBoxOk 2
      ⟨243, 247, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_21 :
    b3a_09bbabb_odBoxOk 2
      ⟨247, 251, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_22 :
    b3a_09bbabb_odBoxOk 2
      ⟨251, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_23 :
    b3a_09bbabb_odBoxOk 2
      ⟨255, 259, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_24 :
    b3a_09bbabb_odBoxOk 2
      ⟨259, 263, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_25 :
    b3a_09bbabb_odBoxOk 2
      ⟨263, 267, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_26 :
    b3a_09bbabb_odBoxOk 2
      ⟨267, 271, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_27 :
    b3a_09bbabb_odBoxOk 2
      ⟨271, 275, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_28 :
    b3a_09bbabb_odBoxOk 2
      ⟨275, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_29 :
    b3a_09bbabb_odBoxOk 2
      ⟨279, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_30 :
    b3a_09bbabb_odBoxOk 2
      ⟨283, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_31 :
    b3a_09bbabb_odBoxOk 2
      ⟨287, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_32 :
    b3a_09bbabb_odBoxOk 2
      ⟨291, 295, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_33 :
    b3a_09bbabb_odBoxOk 2
      ⟨295, 299, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_34 :
    b3a_09bbabb_odBoxOk 2
      ⟨299, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_35 :
    b3a_09bbabb_odBoxOk 2
      ⟨303, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_36 :
    b3a_09bbabb_odBoxOk 2
      ⟨307, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_37 :
    b3a_09bbabb_odBoxOk 2
      ⟨311, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_38 :
    b3a_09bbabb_odBoxOk 2
      ⟨315, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_39 :
    b3a_09bbabb_odBoxOk 2
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_40 :
    b3a_09bbabb_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_41 :
    b3a_09bbabb_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_42 :
    b3a_09bbabb_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_43 :
    b3a_09bbabb_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_44 :
    b3a_09bbabb_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_45 :
    b3a_09bbabb_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_46 :
    b3a_09bbabb_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_47 :
    b3a_09bbabb_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_48 :
    b3a_09bbabb_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_49 :
    b3a_09bbabb_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_50 :
    b3a_09bbabb_odBoxOk 2
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_51 :
    b3a_09bbabb_odBoxOk 2
      ⟨343, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_52 :
    b3a_09bbabb_odBoxOk 2
      ⟨347, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_53 :
    b3a_09bbabb_odBoxOk 2
      ⟨351, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_54 :
    b3a_09bbabb_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_55 :
    b3a_09bbabb_odBoxOk 2
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_56 :
    b3a_09bbabb_odBoxOk 2
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_57 :
    b3a_09bbabb_odBoxOk 2
      ⟨367, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_58 :
    b3a_09bbabb_odBoxOk 2
      ⟨375, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_59 :
    b3a_09bbabb_odBoxOk 2
      ⟨383, 391, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_60 :
    b3a_09bbabb_odBoxOk 2
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_61 :
    b3a_09bbabb_odBoxOk 2
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_62 :
    b3a_09bbabb_odBoxOk 2
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_63 :
    b3a_09bbabb_odBoxOk 2
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_64 :
    b3a_09bbabb_odBoxOk 2
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_65 :
    b3a_09bbabb_odBoxOk 2
      ⟨431, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_66 :
    b3a_09bbabb_odBoxOk 2
      ⟨447, 463, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_67 :
    b3a_09bbabb_odBoxOk 2
      ⟨463, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_68 :
    b3a_09bbabb_odBoxOk 2
      ⟨479, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_69 :
    b3a_09bbabb_odBoxOk 2
      ⟨495, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_70 :
    b3a_09bbabb_odBoxOk 2
      ⟨511, 527, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_71 :
    b3a_09bbabb_odBoxOk 2
      ⟨527, 543, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_72 :
    b3a_09bbabb_odBoxOk 2
      ⟨543, 559, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_73 :
    b3a_09bbabb_odBoxOk 2
      ⟨559, 575, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_74 :
    b3a_09bbabb_odBoxOk 2
      ⟨575, 591, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_75 :
    b3a_09bbabb_odBoxOk 2
      ⟨591, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_76 :
    b3a_09bbabb_odBoxOk 2
      ⟨623, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_77 :
    b3a_09bbabb_odBoxOk 2
      ⟨655, 687, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_78 :
    b3a_09bbabb_odBoxOk 2
      ⟨687, 719, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_79 :
    b3a_09bbabb_odBoxOk 2
      ⟨719, 751, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_80 :
    b3a_09bbabb_odBoxOk 2
      ⟨751, 783, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_81 :
    b3a_09bbabb_odBoxOk 2
      ⟨783, 815, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_82 :
    b3a_09bbabb_odBoxOk 2
      ⟨815, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_83 :
    b3a_09bbabb_odBoxOk 2
      ⟨847, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_84 :
    b3a_09bbabb_odBoxOk 2
      ⟨879, 911, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_85 :
    b3a_09bbabb_odBoxOk 2
      ⟨911, 943, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_86 :
    b3a_09bbabb_odBoxOk 2
      ⟨943, 1007, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_87 :
    b3a_09bbabb_odBoxOk 2
      ⟨1007, 1071, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_88 :
    b3a_09bbabb_odBoxOk 2
      ⟨1071, 1135, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_89 :
    b3a_09bbabb_odBoxOk 2
      ⟨1135, 1199, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_90 :
    b3a_09bbabb_odBoxOk 2
      ⟨1199, 1263, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_91 :
    b3a_09bbabb_odBoxOk 2
      ⟨1263, 1327, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_92 :
    b3a_09bbabb_odBoxOk 2
      ⟨1327, 1391, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_93 :
    b3a_09bbabb_odBoxOk 2
      ⟨1391, 1455, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_94 :
    b3a_09bbabb_odBoxOk 2
      ⟨1455, 1519, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_95 :
    b3a_09bbabb_odBoxOk 2
      ⟨1519, 1647, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_96 :
    b3a_09bbabb_odBoxOk 2
      ⟨1647, 1775, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_97 :
    b3a_09bbabb_odBoxOk 2
      ⟨1775, 1903, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_98 :
    b3a_09bbabb_odBoxOk 2
      ⟨1903, 2031, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_99 :
    b3a_09bbabb_odBoxOk 2
      ⟨2031, 2159, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_100 :
    b3a_09bbabb_odBoxOk 2
      ⟨2159, 2287, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_101 :
    b3a_09bbabb_odBoxOk 2
      ⟨2287, 2415, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_102 :
    b3a_09bbabb_odBoxOk 2
      ⟨2415, 2543, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_103 :
    b3a_09bbabb_odBoxOk 2
      ⟨2543, 2671, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_104 :
    b3a_09bbabb_odBoxOk 2
      ⟨2671, 2927, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_105 :
    b3a_09bbabb_odBoxOk 2
      ⟨2927, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 2
      48 1
      391 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 2
      48 1
      3 1 (b3a_09bbabb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_59 <|
  hr
private theorem b3a_09bbabb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 2
      48 1
      391 64 b3a_09bbabb_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od2_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09bbabb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 2
      48 1
      3 1 b3a_09bbabb_od2_boxes = true :=
  b3a_09bbabb_od2_ok_s0 <|
  b3a_09bbabb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
