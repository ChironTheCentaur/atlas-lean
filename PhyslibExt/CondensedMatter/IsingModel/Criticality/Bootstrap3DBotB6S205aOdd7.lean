/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205aCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.51805]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s2_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_05a_od7_0 :
    b6s2_05a_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_1 :
    b6s2_05a_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_2 :
    b6s2_05a_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_3 :
    b6s2_05a_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_4 :
    b6s2_05a_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_5 :
    b6s2_05a_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_6 :
    b6s2_05a_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_7 :
    b6s2_05a_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_8 :
    b6s2_05a_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_9 :
    b6s2_05a_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_10 :
    b6s2_05a_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_11 :
    b6s2_05a_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_12 :
    b6s2_05a_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_13 :
    b6s2_05a_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_14 :
    b6s2_05a_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_15 :
    b6s2_05a_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_16 :
    b6s2_05a_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_17 :
    b6s2_05a_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_18 :
    b6s2_05a_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_19 :
    b6s2_05a_odBoxOk 7
      ⟨569, 570, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_20 :
    b6s2_05a_odBoxOk 7
      ⟨570, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_21 :
    b6s2_05a_odBoxOk 7
      ⟨571, 572, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_22 :
    b6s2_05a_odBoxOk 7
      ⟨286, 287, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_23 :
    b6s2_05a_odBoxOk 7
      ⟨287, 288, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_24 :
    b6s2_05a_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_25 :
    b6s2_05a_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_26 :
    b6s2_05a_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_27 :
    b6s2_05a_odBoxOk 7
      ⟨291, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_28 :
    b6s2_05a_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_29 :
    b6s2_05a_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_30 :
    b6s2_05a_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_31 :
    b6s2_05a_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_32 :
    b6s2_05a_odBoxOk 7
      ⟨301, 305, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_33 :
    b6s2_05a_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_34 :
    b6s2_05a_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_35 :
    b6s2_05a_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_36 :
    b6s2_05a_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_37 :
    b6s2_05a_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_38 :
    b6s2_05a_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_39 :
    b6s2_05a_odBoxOk 7
      ⟨329, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_40 :
    b6s2_05a_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_41 :
    b6s2_05a_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_42 :
    b6s2_05a_odBoxOk 7
      ⟨353, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_43 :
    b6s2_05a_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_44 :
    b6s2_05a_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_45 :
    b6s2_05a_odBoxOk 7
      ⟨377, 385, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_46 :
    b6s2_05a_odBoxOk 7
      ⟨385, 393, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_47 :
    b6s2_05a_odBoxOk 7
      ⟨393, 401, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_48 :
    b6s2_05a_odBoxOk 7
      ⟨401, 409, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_49 :
    b6s2_05a_odBoxOk 7
      ⟨409, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_50 :
    b6s2_05a_odBoxOk 7
      ⟨417, 433, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_51 :
    b6s2_05a_odBoxOk 7
      ⟨433, 449, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_52 :
    b6s2_05a_odBoxOk 7
      ⟨449, 465, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_53 :
    b6s2_05a_odBoxOk 7
      ⟨465, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_54 :
    b6s2_05a_odBoxOk 7
      ⟨481, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_55 :
    b6s2_05a_odBoxOk 7
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_56 :
    b6s2_05a_odBoxOk 7
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_57 :
    b6s2_05a_odBoxOk 7
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_58 :
    b6s2_05a_odBoxOk 7
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_59 :
    b6s2_05a_odBoxOk 7
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_60 :
    b6s2_05a_odBoxOk 7
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_61 :
    b6s2_05a_odBoxOk 7
      ⟨593, 609, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_62 :
    b6s2_05a_odBoxOk 7
      ⟨609, 625, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_63 :
    b6s2_05a_odBoxOk 7
      ⟨625, 641, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_64 :
    b6s2_05a_odBoxOk 7
      ⟨641, 657, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_65 :
    b6s2_05a_odBoxOk 7
      ⟨657, 689, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_66 :
    b6s2_05a_odBoxOk 7
      ⟨689, 721, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_67 :
    b6s2_05a_odBoxOk 7
      ⟨721, 753, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_68 :
    b6s2_05a_odBoxOk 7
      ⟨753, 785, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_69 :
    b6s2_05a_odBoxOk 7
      ⟨785, 817, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_70 :
    b6s2_05a_odBoxOk 7
      ⟨817, 849, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_71 :
    b6s2_05a_odBoxOk 7
      ⟨849, 881, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_72 :
    b6s2_05a_odBoxOk 7
      ⟨881, 913, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_73 :
    b6s2_05a_odBoxOk 7
      ⟨913, 945, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_74 :
    b6s2_05a_odBoxOk 7
      ⟨945, 977, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_75 :
    b6s2_05a_odBoxOk 7
      ⟨977, 1009, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_76 :
    b6s2_05a_odBoxOk 7
      ⟨1009, 1041, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_77 :
    b6s2_05a_odBoxOk 7
      ⟨1041, 1073, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_78 :
    b6s2_05a_odBoxOk 7
      ⟨1073, 1105, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_79 :
    b6s2_05a_odBoxOk 7
      ⟨1105, 1169, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_80 :
    b6s2_05a_odBoxOk 7
      ⟨1169, 1233, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_81 :
    b6s2_05a_odBoxOk 7
      ⟨1233, 1297, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_82 :
    b6s2_05a_odBoxOk 7
      ⟨1297, 1361, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_83 :
    b6s2_05a_odBoxOk 7
      ⟨1361, 1425, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_84 :
    b6s2_05a_odBoxOk 7
      ⟨2850, 2961, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_85 :
    b6s2_05a_odBoxOk 7
      ⟨2961, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 7
      48 1
      577 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 7
      48 1
      8 1 (b6s2_05a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_59 <|
  hr
private theorem b6s2_05a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 7
      48 1
      577 32 b6s2_05a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_05a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 7
      48 1
      8 1 b6s2_05a_od7_boxes = true :=
  b6s2_05a_od7_ok_s0 <|
  b6s2_05a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
