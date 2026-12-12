/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.29125,1.2925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7ba_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09abb_od7_0 :
    m7ba_09abb_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_1 :
    m7ba_09abb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_2 :
    m7ba_09abb_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_3 :
    m7ba_09abb_odBoxOk 7
      ⟨132, 133, 16, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_4 :
    m7ba_09abb_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_5 :
    m7ba_09abb_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_6 :
    m7ba_09abb_odBoxOk 7
      ⟨268, 269, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_7 :
    m7ba_09abb_odBoxOk 7
      ⟨538, 539, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_8 :
    m7ba_09abb_odBoxOk 7
      ⟨539, 540, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_9 :
    m7ba_09abb_odBoxOk 7
      ⟨540, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_10 :
    m7ba_09abb_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_11 :
    m7ba_09abb_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_12 :
    m7ba_09abb_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_13 :
    m7ba_09abb_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_14 :
    m7ba_09abb_odBoxOk 7
      ⟨545, 546, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_15 :
    m7ba_09abb_odBoxOk 7
      ⟨273, 274, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_16 :
    m7ba_09abb_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_17 :
    m7ba_09abb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_18 :
    m7ba_09abb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_19 :
    m7ba_09abb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_20 :
    m7ba_09abb_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_21 :
    m7ba_09abb_odBoxOk 7
      ⟨279, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_22 :
    m7ba_09abb_odBoxOk 7
      ⟨281, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_23 :
    m7ba_09abb_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_24 :
    m7ba_09abb_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_25 :
    m7ba_09abb_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_26 :
    m7ba_09abb_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_27 :
    m7ba_09abb_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_28 :
    m7ba_09abb_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_29 :
    m7ba_09abb_odBoxOk 7
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_30 :
    m7ba_09abb_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_31 :
    m7ba_09abb_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_32 :
    m7ba_09abb_odBoxOk 7
      ⟨301, 305, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_33 :
    m7ba_09abb_odBoxOk 7
      ⟨305, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_34 :
    m7ba_09abb_odBoxOk 7
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_35 :
    m7ba_09abb_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_36 :
    m7ba_09abb_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_37 :
    m7ba_09abb_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_38 :
    m7ba_09abb_odBoxOk 7
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_39 :
    m7ba_09abb_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_40 :
    m7ba_09abb_odBoxOk 7
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_41 :
    m7ba_09abb_odBoxOk 7
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_42 :
    m7ba_09abb_odBoxOk 7
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_43 :
    m7ba_09abb_odBoxOk 7
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_44 :
    m7ba_09abb_odBoxOk 7
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_45 :
    m7ba_09abb_odBoxOk 7
      ⟨353, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_46 :
    m7ba_09abb_odBoxOk 7
      ⟨361, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_47 :
    m7ba_09abb_odBoxOk 7
      ⟨369, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_48 :
    m7ba_09abb_odBoxOk 7
      ⟨377, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_49 :
    m7ba_09abb_odBoxOk 7
      ⟨385, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_50 :
    m7ba_09abb_odBoxOk 7
      ⟨393, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_51 :
    m7ba_09abb_odBoxOk 7
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_52 :
    m7ba_09abb_odBoxOk 7
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_53 :
    m7ba_09abb_odBoxOk 7
      ⟨417, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_54 :
    m7ba_09abb_odBoxOk 7
      ⟨425, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_55 :
    m7ba_09abb_odBoxOk 7
      ⟨433, 441, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_56 :
    m7ba_09abb_odBoxOk 7
      ⟨441, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_57 :
    m7ba_09abb_odBoxOk 7
      ⟨449, 465, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_58 :
    m7ba_09abb_odBoxOk 7
      ⟨465, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_59 :
    m7ba_09abb_odBoxOk 7
      ⟨481, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_60 :
    m7ba_09abb_odBoxOk 7
      ⟨497, 513, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_61 :
    m7ba_09abb_odBoxOk 7
      ⟨513, 529, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_62 :
    m7ba_09abb_odBoxOk 7
      ⟨529, 545, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_63 :
    m7ba_09abb_odBoxOk 7
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_64 :
    m7ba_09abb_odBoxOk 7
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_65 :
    m7ba_09abb_odBoxOk 7
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_66 :
    m7ba_09abb_odBoxOk 7
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_67 :
    m7ba_09abb_odBoxOk 7
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_68 :
    m7ba_09abb_odBoxOk 7
      ⟨625, 641, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_69 :
    m7ba_09abb_odBoxOk 7
      ⟨641, 657, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_70 :
    m7ba_09abb_odBoxOk 7
      ⟨657, 689, 32, 28, 16, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_71 :
    m7ba_09abb_odBoxOk 7
      ⟨689, 721, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_72 :
    m7ba_09abb_odBoxOk 7
      ⟨721, 753, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_73 :
    m7ba_09abb_odBoxOk 7
      ⟨753, 785, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_74 :
    m7ba_09abb_odBoxOk 7
      ⟨785, 817, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_75 :
    m7ba_09abb_odBoxOk 7
      ⟨817, 849, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_76 :
    m7ba_09abb_odBoxOk 7
      ⟨849, 881, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_77 :
    m7ba_09abb_odBoxOk 7
      ⟨881, 913, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_78 :
    m7ba_09abb_odBoxOk 7
      ⟨913, 945, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_79 :
    m7ba_09abb_odBoxOk 7
      ⟨945, 977, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_80 :
    m7ba_09abb_odBoxOk 7
      ⟨977, 1009, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_81 :
    m7ba_09abb_odBoxOk 7
      ⟨1009, 1041, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_82 :
    m7ba_09abb_odBoxOk 7
      ⟨1041, 1105, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_83 :
    m7ba_09abb_odBoxOk 7
      ⟨1105, 1169, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_84 :
    m7ba_09abb_odBoxOk 7
      ⟨1169, 1233, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_85 :
    m7ba_09abb_odBoxOk 7
      ⟨1233, 1297, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_86 :
    m7ba_09abb_odBoxOk 7
      ⟨1297, 1361, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_87 :
    m7ba_09abb_odBoxOk 7
      ⟨1361, 1425, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_88 :
    m7ba_09abb_odBoxOk 7
      ⟨2850, 2961, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_89 :
    m7ba_09abb_odBoxOk 7
      ⟨2961, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 7
      48 1
      497 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 7
      48 1
      8 1 (m7ba_09abb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_59 <|
  hr
private theorem m7ba_09abb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 7
      48 1
      497 32 m7ba_09abb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od7_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_09abb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 7
      48 1
      8 1 m7ba_09abb_od7_boxes = true :=
  m7ba_09abb_od7_ok_s0 <|
  m7ba_09abb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
