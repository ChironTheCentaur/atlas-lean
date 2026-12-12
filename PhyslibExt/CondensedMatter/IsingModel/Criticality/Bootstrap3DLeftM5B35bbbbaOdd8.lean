/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Odd Chunk 8 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od8_0 :
    m5b_35bbbba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_1 :
    m5b_35bbbba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_2 :
    m5b_35bbbba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_3 :
    m5b_35bbbba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_4 :
    m5b_35bbbba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_5 :
    m5b_35bbbba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_6 :
    m5b_35bbbba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_7 :
    m5b_35bbbba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_8 :
    m5b_35bbbba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_9 :
    m5b_35bbbba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_10 :
    m5b_35bbbba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_11 :
    m5b_35bbbba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_12 :
    m5b_35bbbba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_13 :
    m5b_35bbbba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_14 :
    m5b_35bbbba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_15 :
    m5b_35bbbba_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_16 :
    m5b_35bbbba_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_17 :
    m5b_35bbbba_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_18 :
    m5b_35bbbba_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_19 :
    m5b_35bbbba_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_20 :
    m5b_35bbbba_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_21 :
    m5b_35bbbba_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_22 :
    m5b_35bbbba_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_23 :
    m5b_35bbbba_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_24 :
    m5b_35bbbba_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_25 :
    m5b_35bbbba_odBoxOk 8
      ⟨331, 333, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_26 :
    m5b_35bbbba_odBoxOk 8
      ⟨333, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_27 :
    m5b_35bbbba_odBoxOk 8
      ⟨335, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_28 :
    m5b_35bbbba_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_29 :
    m5b_35bbbba_odBoxOk 8
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_30 :
    m5b_35bbbba_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_31 :
    m5b_35bbbba_odBoxOk 8
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_32 :
    m5b_35bbbba_odBoxOk 8
      ⟨345, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_33 :
    m5b_35bbbba_odBoxOk 8
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_34 :
    m5b_35bbbba_odBoxOk 8
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_35 :
    m5b_35bbbba_odBoxOk 8
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_36 :
    m5b_35bbbba_odBoxOk 8
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_37 :
    m5b_35bbbba_odBoxOk 8
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_38 :
    m5b_35bbbba_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_39 :
    m5b_35bbbba_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_40 :
    m5b_35bbbba_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_41 :
    m5b_35bbbba_odBoxOk 8
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_42 :
    m5b_35bbbba_odBoxOk 8
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_43 :
    m5b_35bbbba_odBoxOk 8
      ⟨389, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_44 :
    m5b_35bbbba_odBoxOk 8
      ⟨393, 401, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_45 :
    m5b_35bbbba_odBoxOk 8
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_46 :
    m5b_35bbbba_odBoxOk 8
      ⟨409, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_47 :
    m5b_35bbbba_odBoxOk 8
      ⟨417, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_48 :
    m5b_35bbbba_odBoxOk 8
      ⟨425, 433, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_49 :
    m5b_35bbbba_odBoxOk 8
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_50 :
    m5b_35bbbba_odBoxOk 8
      ⟨441, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_51 :
    m5b_35bbbba_odBoxOk 8
      ⟨449, 457, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_52 :
    m5b_35bbbba_odBoxOk 8
      ⟨457, 465, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_53 :
    m5b_35bbbba_odBoxOk 8
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_54 :
    m5b_35bbbba_odBoxOk 8
      ⟨473, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_55 :
    m5b_35bbbba_odBoxOk 8
      ⟨481, 489, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_56 :
    m5b_35bbbba_odBoxOk 8
      ⟨489, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_57 :
    m5b_35bbbba_odBoxOk 8
      ⟨497, 513, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_58 :
    m5b_35bbbba_odBoxOk 8
      ⟨513, 529, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_59 :
    m5b_35bbbba_odBoxOk 8
      ⟨529, 545, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_60 :
    m5b_35bbbba_odBoxOk 8
      ⟨545, 561, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_61 :
    m5b_35bbbba_odBoxOk 8
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_62 :
    m5b_35bbbba_odBoxOk 8
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_63 :
    m5b_35bbbba_odBoxOk 8
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_64 :
    m5b_35bbbba_odBoxOk 8
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_65 :
    m5b_35bbbba_odBoxOk 8
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_66 :
    m5b_35bbbba_odBoxOk 8
      ⟨641, 673, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_67 :
    m5b_35bbbba_odBoxOk 8
      ⟨673, 705, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_68 :
    m5b_35bbbba_odBoxOk 8
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_69 :
    m5b_35bbbba_odBoxOk 8
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_70 :
    m5b_35bbbba_odBoxOk 8
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_71 :
    m5b_35bbbba_odBoxOk 8
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_72 :
    m5b_35bbbba_odBoxOk 8
      ⟨833, 865, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_73 :
    m5b_35bbbba_odBoxOk 8
      ⟨865, 897, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_74 :
    m5b_35bbbba_odBoxOk 8
      ⟨897, 929, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_75 :
    m5b_35bbbba_odBoxOk 8
      ⟨929, 993, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_76 :
    m5b_35bbbba_odBoxOk 8
      ⟨993, 1057, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_77 :
    m5b_35bbbba_odBoxOk 8
      ⟨1057, 1121, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_78 :
    m5b_35bbbba_odBoxOk 8
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_79 :
    m5b_35bbbba_odBoxOk 8
      ⟨1185, 1249, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_80 :
    m5b_35bbbba_odBoxOk 8
      ⟨1249, 1313, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_81 :
    m5b_35bbbba_odBoxOk 8
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_82 :
    m5b_35bbbba_odBoxOk 8
      ⟨1377, 1441, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_83 :
    m5b_35bbbba_odBoxOk 8
      ⟨1441, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 8
      48 1
      545 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 8
      48 1
      9 1 (m5b_35bbbba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_59 <|
  hr
private theorem m5b_35bbbba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 8
      48 1
      545 32 m5b_35bbbba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od8_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbbba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 8
      48 1
      9 1 m5b_35bbbba_od8_boxes = true :=
  m5b_35bbbba_od8_ok_s0 <|
  m5b_35bbbba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
