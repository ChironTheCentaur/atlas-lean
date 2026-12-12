/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408abaCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.36,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_08aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_08aba_od7_0 :
    b4_08aba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_1 :
    b4_08aba_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_2 :
    b4_08aba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_3 :
    b4_08aba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_4 :
    b4_08aba_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_5 :
    b4_08aba_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_6 :
    b4_08aba_odBoxOk 7
      ⟨267, 268, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_7 :
    b4_08aba_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_8 :
    b4_08aba_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_9 :
    b4_08aba_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_10 :
    b4_08aba_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_11 :
    b4_08aba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_12 :
    b4_08aba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_13 :
    b4_08aba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_14 :
    b4_08aba_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_15 :
    b4_08aba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_16 :
    b4_08aba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_17 :
    b4_08aba_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_18 :
    b4_08aba_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_19 :
    b4_08aba_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_20 :
    b4_08aba_odBoxOk 7
      ⟨281, 283, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_21 :
    b4_08aba_odBoxOk 7
      ⟨283, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_22 :
    b4_08aba_odBoxOk 7
      ⟨285, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_23 :
    b4_08aba_odBoxOk 7
      ⟨287, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_24 :
    b4_08aba_odBoxOk 7
      ⟨289, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_25 :
    b4_08aba_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_26 :
    b4_08aba_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_27 :
    b4_08aba_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_28 :
    b4_08aba_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_29 :
    b4_08aba_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_30 :
    b4_08aba_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_31 :
    b4_08aba_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_32 :
    b4_08aba_odBoxOk 7
      ⟨305, 309, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_33 :
    b4_08aba_odBoxOk 7
      ⟨309, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_34 :
    b4_08aba_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_35 :
    b4_08aba_odBoxOk 7
      ⟨317, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_36 :
    b4_08aba_odBoxOk 7
      ⟨321, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_37 :
    b4_08aba_odBoxOk 7
      ⟨325, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_38 :
    b4_08aba_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_39 :
    b4_08aba_odBoxOk 7
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_40 :
    b4_08aba_odBoxOk 7
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_41 :
    b4_08aba_odBoxOk 7
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_42 :
    b4_08aba_odBoxOk 7
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_43 :
    b4_08aba_odBoxOk 7
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_44 :
    b4_08aba_odBoxOk 7
      ⟨353, 357, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_45 :
    b4_08aba_odBoxOk 7
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_46 :
    b4_08aba_odBoxOk 7
      ⟨361, 369, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_47 :
    b4_08aba_odBoxOk 7
      ⟨369, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_48 :
    b4_08aba_odBoxOk 7
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_49 :
    b4_08aba_odBoxOk 7
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_50 :
    b4_08aba_odBoxOk 7
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_51 :
    b4_08aba_odBoxOk 7
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_52 :
    b4_08aba_odBoxOk 7
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_53 :
    b4_08aba_odBoxOk 7
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_54 :
    b4_08aba_odBoxOk 7
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_55 :
    b4_08aba_odBoxOk 7
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_56 :
    b4_08aba_odBoxOk 7
      ⟨441, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_57 :
    b4_08aba_odBoxOk 7
      ⟨449, 457, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_58 :
    b4_08aba_odBoxOk 7
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_59 :
    b4_08aba_odBoxOk 7
      ⟨465, 481, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_60 :
    b4_08aba_odBoxOk 7
      ⟨481, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_61 :
    b4_08aba_odBoxOk 7
      ⟨497, 513, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_62 :
    b4_08aba_odBoxOk 7
      ⟨513, 529, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_63 :
    b4_08aba_odBoxOk 7
      ⟨529, 545, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_64 :
    b4_08aba_odBoxOk 7
      ⟨545, 561, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_65 :
    b4_08aba_odBoxOk 7
      ⟨561, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_66 :
    b4_08aba_odBoxOk 7
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_67 :
    b4_08aba_odBoxOk 7
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_68 :
    b4_08aba_odBoxOk 7
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_69 :
    b4_08aba_odBoxOk 7
      ⟨625, 657, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_70 :
    b4_08aba_odBoxOk 7
      ⟨657, 689, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_71 :
    b4_08aba_odBoxOk 7
      ⟨689, 721, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_72 :
    b4_08aba_odBoxOk 7
      ⟨721, 753, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_73 :
    b4_08aba_odBoxOk 7
      ⟨753, 785, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_74 :
    b4_08aba_odBoxOk 7
      ⟨785, 817, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_75 :
    b4_08aba_odBoxOk 7
      ⟨817, 849, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_76 :
    b4_08aba_odBoxOk 7
      ⟨849, 881, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_77 :
    b4_08aba_odBoxOk 7
      ⟨881, 913, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_78 :
    b4_08aba_odBoxOk 7
      ⟨913, 977, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_79 :
    b4_08aba_odBoxOk 7
      ⟨977, 1041, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_80 :
    b4_08aba_odBoxOk 7
      ⟨1041, 1105, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_81 :
    b4_08aba_odBoxOk 7
      ⟨1105, 1169, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_82 :
    b4_08aba_odBoxOk 7
      ⟨1169, 1233, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_83 :
    b4_08aba_odBoxOk 7
      ⟨1233, 1297, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_84 :
    b4_08aba_odBoxOk 7
      ⟨1297, 1361, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_85 :
    b4_08aba_odBoxOk 7
      ⟨1361, 1425, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_86 :
    b4_08aba_odBoxOk 7
      ⟨1425, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08aba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08aba_pPos b4_08aba_pNeg b4_08aba_pPosCol b4_08aba_pNegCol
      10354 10368 27200 27225 20000 7
      48 1
      481 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08aba_pPos b4_08aba_pNeg b4_08aba_pPosCol b4_08aba_pNegCol
      10354 10368 27200 27225 20000 7
      48 1
      8 1 (b4_08aba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_59 <|
  hr
private theorem b4_08aba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08aba_pPos b4_08aba_pNeg b4_08aba_pPosCol b4_08aba_pNegCol
      10354 10368 27200 27225 20000 7
      48 1
      481 32 b4_08aba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08aba_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_08aba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08aba_pPos b4_08aba_pNeg b4_08aba_pPosCol b4_08aba_pNegCol
      10354 10368 27200 27225 20000 7
      48 1
      8 1 b4_08aba_od7_boxes = true :=
  b4_08aba_od7_ok_s0 <|
  b4_08aba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
