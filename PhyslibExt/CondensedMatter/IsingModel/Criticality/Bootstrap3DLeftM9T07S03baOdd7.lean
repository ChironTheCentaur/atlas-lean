/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03baCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.516875]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07s_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03ba_od7_0 :
    m9t07s_03ba_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_1 :
    m9t07s_03ba_odBoxOk 7
      ⟨129, 131, 16, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_2 :
    m9t07s_03ba_odBoxOk 7
      ⟨131, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_3 :
    m9t07s_03ba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_4 :
    m9t07s_03ba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_5 :
    m9t07s_03ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_6 :
    m9t07s_03ba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_7 :
    m9t07s_03ba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_8 :
    m9t07s_03ba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_9 :
    m9t07s_03ba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_10 :
    m9t07s_03ba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_11 :
    m9t07s_03ba_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_12 :
    m9t07s_03ba_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_13 :
    m9t07s_03ba_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_14 :
    m9t07s_03ba_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_15 :
    m9t07s_03ba_odBoxOk 7
      ⟨562, 563, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_16 :
    m9t07s_03ba_odBoxOk 7
      ⟨1126, 1127, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_17 :
    m9t07s_03ba_odBoxOk 7
      ⟨1127, 1128, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_18 :
    m9t07s_03ba_odBoxOk 7
      ⟨1128, 1129, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_19 :
    m9t07s_03ba_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_20 :
    m9t07s_03ba_odBoxOk 7
      ⟨565, 566, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_21 :
    m9t07s_03ba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_22 :
    m9t07s_03ba_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_23 :
    m9t07s_03ba_odBoxOk 7
      ⟨284, 285, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_24 :
    m9t07s_03ba_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_25 :
    m9t07s_03ba_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_26 :
    m9t07s_03ba_odBoxOk 7
      ⟨287, 289, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_27 :
    m9t07s_03ba_odBoxOk 7
      ⟨289, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_28 :
    m9t07s_03ba_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_29 :
    m9t07s_03ba_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_30 :
    m9t07s_03ba_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_31 :
    m9t07s_03ba_odBoxOk 7
      ⟨297, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_32 :
    m9t07s_03ba_odBoxOk 7
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_33 :
    m9t07s_03ba_odBoxOk 7
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_34 :
    m9t07s_03ba_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_35 :
    m9t07s_03ba_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_36 :
    m9t07s_03ba_odBoxOk 7
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_37 :
    m9t07s_03ba_odBoxOk 7
      ⟨321, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_38 :
    m9t07s_03ba_odBoxOk 7
      ⟨329, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_39 :
    m9t07s_03ba_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_40 :
    m9t07s_03ba_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_41 :
    m9t07s_03ba_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_42 :
    m9t07s_03ba_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_43 :
    m9t07s_03ba_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_44 :
    m9t07s_03ba_odBoxOk 7
      ⟨377, 385, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_45 :
    m9t07s_03ba_odBoxOk 7
      ⟨385, 393, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_46 :
    m9t07s_03ba_odBoxOk 7
      ⟨393, 401, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_47 :
    m9t07s_03ba_odBoxOk 7
      ⟨401, 417, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_48 :
    m9t07s_03ba_odBoxOk 7
      ⟨417, 433, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_49 :
    m9t07s_03ba_odBoxOk 7
      ⟨433, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_50 :
    m9t07s_03ba_odBoxOk 7
      ⟨449, 465, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_51 :
    m9t07s_03ba_odBoxOk 7
      ⟨465, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_52 :
    m9t07s_03ba_odBoxOk 7
      ⟨481, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_53 :
    m9t07s_03ba_odBoxOk 7
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_54 :
    m9t07s_03ba_odBoxOk 7
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_55 :
    m9t07s_03ba_odBoxOk 7
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_56 :
    m9t07s_03ba_odBoxOk 7
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_57 :
    m9t07s_03ba_odBoxOk 7
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_58 :
    m9t07s_03ba_odBoxOk 7
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_59 :
    m9t07s_03ba_odBoxOk 7
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_60 :
    m9t07s_03ba_odBoxOk 7
      ⟨609, 641, 32, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_61 :
    m9t07s_03ba_odBoxOk 7
      ⟨641, 673, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_62 :
    m9t07s_03ba_odBoxOk 7
      ⟨673, 705, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_63 :
    m9t07s_03ba_odBoxOk 7
      ⟨705, 737, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_64 :
    m9t07s_03ba_odBoxOk 7
      ⟨737, 769, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_65 :
    m9t07s_03ba_odBoxOk 7
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_66 :
    m9t07s_03ba_odBoxOk 7
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_67 :
    m9t07s_03ba_odBoxOk 7
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_68 :
    m9t07s_03ba_odBoxOk 7
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_69 :
    m9t07s_03ba_odBoxOk 7
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_70 :
    m9t07s_03ba_odBoxOk 7
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_71 :
    m9t07s_03ba_odBoxOk 7
      ⟨961, 993, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_72 :
    m9t07s_03ba_odBoxOk 7
      ⟨993, 1025, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_73 :
    m9t07s_03ba_odBoxOk 7
      ⟨1025, 1089, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_74 :
    m9t07s_03ba_odBoxOk 7
      ⟨1089, 1153, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_75 :
    m9t07s_03ba_odBoxOk 7
      ⟨1153, 1217, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_76 :
    m9t07s_03ba_odBoxOk 7
      ⟨1217, 1281, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_77 :
    m9t07s_03ba_odBoxOk 7
      ⟨1281, 1345, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_78 :
    m9t07s_03ba_odBoxOk 7
      ⟨1345, 1409, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_79 :
    m9t07s_03ba_odBoxOk 7
      ⟨2818, 2945, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_80 :
    m9t07s_03ba_odBoxOk 7
      ⟨2945, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03ba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 7
      48 1
      609 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 7
      48 1
      8 1 (m9t07s_03ba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_59 <|
  hr
private theorem m9t07s_03ba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 7
      48 1
      609 32 m9t07s_03ba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03ba_od7_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03ba_pPos m9t07s_03ba_pNeg m9t07s_03ba_pPosCol m9t07s_03ba_pNegCol
      4134 4135 11182 11184 8000 7
      48 1
      8 1 m9t07s_03ba_od7_boxes = true :=
  m9t07s_03ba_od7_ok_s0 <|
  m9t07s_03ba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
