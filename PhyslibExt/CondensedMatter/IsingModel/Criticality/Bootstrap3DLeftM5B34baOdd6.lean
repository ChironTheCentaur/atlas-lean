/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34baCore

/-!
# Mixed Odd Chunk 6 for `[0.5105,0.51125]x[1.3225,1.325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m5b_34ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34ba_od6_0 :
    m5b_34ba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_1 :
    m5b_34ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_2 :
    m5b_34ba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_3 :
    m5b_34ba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_4 :
    m5b_34ba_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_5 :
    m5b_34ba_odBoxOk 6
      ⟨117, 118, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_6 :
    m5b_34ba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_7 :
    m5b_34ba_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_8 :
    m5b_34ba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_9 :
    m5b_34ba_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_10 :
    m5b_34ba_odBoxOk 6
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_11 :
    m5b_34ba_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_12 :
    m5b_34ba_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_13 :
    m5b_34ba_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_14 :
    m5b_34ba_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_15 :
    m5b_34ba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_16 :
    m5b_34ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_17 :
    m5b_34ba_odBoxOk 6
      ⟨247, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_18 :
    m5b_34ba_odBoxOk 6
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_19 :
    m5b_34ba_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_20 :
    m5b_34ba_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_21 :
    m5b_34ba_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_22 :
    m5b_34ba_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_23 :
    m5b_34ba_odBoxOk 6
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_24 :
    m5b_34ba_odBoxOk 6
      ⟨261, 265, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_25 :
    m5b_34ba_odBoxOk 6
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_26 :
    m5b_34ba_odBoxOk 6
      ⟨269, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_27 :
    m5b_34ba_odBoxOk 6
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_28 :
    m5b_34ba_odBoxOk 6
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_29 :
    m5b_34ba_odBoxOk 6
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_30 :
    m5b_34ba_odBoxOk 6
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_31 :
    m5b_34ba_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_32 :
    m5b_34ba_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_33 :
    m5b_34ba_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_34 :
    m5b_34ba_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_35 :
    m5b_34ba_odBoxOk 6
      ⟨305, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_36 :
    m5b_34ba_odBoxOk 6
      ⟨309, 313, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_37 :
    m5b_34ba_odBoxOk 6
      ⟨313, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_38 :
    m5b_34ba_odBoxOk 6
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_39 :
    m5b_34ba_odBoxOk 6
      ⟨321, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_40 :
    m5b_34ba_odBoxOk 6
      ⟨329, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_41 :
    m5b_34ba_odBoxOk 6
      ⟨337, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_42 :
    m5b_34ba_odBoxOk 6
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_43 :
    m5b_34ba_odBoxOk 6
      ⟨353, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_44 :
    m5b_34ba_odBoxOk 6
      ⟨361, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_45 :
    m5b_34ba_odBoxOk 6
      ⟨369, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_46 :
    m5b_34ba_odBoxOk 6
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_47 :
    m5b_34ba_odBoxOk 6
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_48 :
    m5b_34ba_odBoxOk 6
      ⟨393, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_49 :
    m5b_34ba_odBoxOk 6
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_50 :
    m5b_34ba_odBoxOk 6
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_51 :
    m5b_34ba_odBoxOk 6
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_52 :
    m5b_34ba_odBoxOk 6
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_53 :
    m5b_34ba_odBoxOk 6
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_54 :
    m5b_34ba_odBoxOk 6
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_55 :
    m5b_34ba_odBoxOk 6
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_56 :
    m5b_34ba_odBoxOk 6
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_57 :
    m5b_34ba_odBoxOk 6
      ⟨465, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_58 :
    m5b_34ba_odBoxOk 6
      ⟨481, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_59 :
    m5b_34ba_odBoxOk 6
      ⟨497, 513, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_60 :
    m5b_34ba_odBoxOk 6
      ⟨513, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_61 :
    m5b_34ba_odBoxOk 6
      ⟨529, 545, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_62 :
    m5b_34ba_odBoxOk 6
      ⟨545, 561, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_63 :
    m5b_34ba_odBoxOk 6
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_64 :
    m5b_34ba_odBoxOk 6
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_65 :
    m5b_34ba_odBoxOk 6
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_66 :
    m5b_34ba_odBoxOk 6
      ⟨609, 641, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_67 :
    m5b_34ba_odBoxOk 6
      ⟨641, 673, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_68 :
    m5b_34ba_odBoxOk 6
      ⟨673, 705, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_69 :
    m5b_34ba_odBoxOk 6
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_70 :
    m5b_34ba_odBoxOk 6
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_71 :
    m5b_34ba_odBoxOk 6
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_72 :
    m5b_34ba_odBoxOk 6
      ⟨801, 833, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_73 :
    m5b_34ba_odBoxOk 6
      ⟨833, 865, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_74 :
    m5b_34ba_odBoxOk 6
      ⟨865, 897, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_75 :
    m5b_34ba_odBoxOk 6
      ⟨897, 961, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_76 :
    m5b_34ba_odBoxOk 6
      ⟨961, 1025, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_77 :
    m5b_34ba_odBoxOk 6
      ⟨1025, 1089, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_78 :
    m5b_34ba_odBoxOk 6
      ⟨1089, 1153, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_79 :
    m5b_34ba_odBoxOk 6
      ⟨1153, 1217, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_80 :
    m5b_34ba_odBoxOk 6
      ⟨1217, 1281, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_81 :
    m5b_34ba_odBoxOk 6
      ⟨1281, 1345, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_82 :
    m5b_34ba_odBoxOk 6
      ⟨1345, 1409, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_83 :
    m5b_34ba_odBoxOk 6
      ⟨2818, 2945, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_84 :
    m5b_34ba_odBoxOk 6
      ⟨2945, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 6
      48 1
      513 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 6
      48 1
      7 1 (m5b_34ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_59 <|
  hr
private theorem m5b_34ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 6
      48 1
      513 32 m5b_34ba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od6_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_34ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 6
      48 1
      7 1 m5b_34ba_od6_boxes = true :=
  m5b_34ba_od6_ok_s0 <|
  m5b_34ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
