/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q01abCore

/-!
# Mixed Odd Chunk 7 for `[0.51525,0.5155]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07q_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_01ab_od7_0 :
    m9t07q_01ab_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_1 :
    m9t07q_01ab_odBoxOk 7
      ⟨129, 131, 16, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_2 :
    m9t07q_01ab_odBoxOk 7
      ⟨131, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_3 :
    m9t07q_01ab_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_4 :
    m9t07q_01ab_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_5 :
    m9t07q_01ab_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_6 :
    m9t07q_01ab_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_7 :
    m9t07q_01ab_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_8 :
    m9t07q_01ab_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_9 :
    m9t07q_01ab_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_10 :
    m9t07q_01ab_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_11 :
    m9t07q_01ab_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_12 :
    m9t07q_01ab_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_13 :
    m9t07q_01ab_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_14 :
    m9t07q_01ab_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_15 :
    m9t07q_01ab_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_16 :
    m9t07q_01ab_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_17 :
    m9t07q_01ab_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_18 :
    m9t07q_01ab_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_19 :
    m9t07q_01ab_odBoxOk 7
      ⟨283, 284, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_20 :
    m9t07q_01ab_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_21 :
    m9t07q_01ab_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_22 :
    m9t07q_01ab_odBoxOk 7
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_23 :
    m9t07q_01ab_odBoxOk 7
      ⟨287, 289, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_24 :
    m9t07q_01ab_odBoxOk 7
      ⟨289, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_25 :
    m9t07q_01ab_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_26 :
    m9t07q_01ab_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_27 :
    m9t07q_01ab_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_28 :
    m9t07q_01ab_odBoxOk 7
      ⟨297, 301, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_29 :
    m9t07q_01ab_odBoxOk 7
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_30 :
    m9t07q_01ab_odBoxOk 7
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_31 :
    m9t07q_01ab_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_32 :
    m9t07q_01ab_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_33 :
    m9t07q_01ab_odBoxOk 7
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_34 :
    m9t07q_01ab_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_35 :
    m9t07q_01ab_odBoxOk 7
      ⟨325, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_36 :
    m9t07q_01ab_odBoxOk 7
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_37 :
    m9t07q_01ab_odBoxOk 7
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_38 :
    m9t07q_01ab_odBoxOk 7
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_39 :
    m9t07q_01ab_odBoxOk 7
      ⟨357, 365, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_40 :
    m9t07q_01ab_odBoxOk 7
      ⟨365, 373, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_41 :
    m9t07q_01ab_odBoxOk 7
      ⟨373, 381, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_42 :
    m9t07q_01ab_odBoxOk 7
      ⟨381, 389, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_43 :
    m9t07q_01ab_odBoxOk 7
      ⟨389, 397, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_44 :
    m9t07q_01ab_odBoxOk 7
      ⟨397, 405, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_45 :
    m9t07q_01ab_odBoxOk 7
      ⟨405, 413, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_46 :
    m9t07q_01ab_odBoxOk 7
      ⟨413, 421, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_47 :
    m9t07q_01ab_odBoxOk 7
      ⟨421, 437, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_48 :
    m9t07q_01ab_odBoxOk 7
      ⟨437, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_49 :
    m9t07q_01ab_odBoxOk 7
      ⟨453, 469, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_50 :
    m9t07q_01ab_odBoxOk 7
      ⟨469, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_51 :
    m9t07q_01ab_odBoxOk 7
      ⟨485, 501, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_52 :
    m9t07q_01ab_odBoxOk 7
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_53 :
    m9t07q_01ab_odBoxOk 7
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_54 :
    m9t07q_01ab_odBoxOk 7
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_55 :
    m9t07q_01ab_odBoxOk 7
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_56 :
    m9t07q_01ab_odBoxOk 7
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_57 :
    m9t07q_01ab_odBoxOk 7
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_58 :
    m9t07q_01ab_odBoxOk 7
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_59 :
    m9t07q_01ab_odBoxOk 7
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_60 :
    m9t07q_01ab_odBoxOk 7
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_61 :
    m9t07q_01ab_odBoxOk 7
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_62 :
    m9t07q_01ab_odBoxOk 7
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_63 :
    m9t07q_01ab_odBoxOk 7
      ⟨677, 693, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_64 :
    m9t07q_01ab_odBoxOk 7
      ⟨693, 725, 32, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_65 :
    m9t07q_01ab_odBoxOk 7
      ⟨725, 757, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_66 :
    m9t07q_01ab_odBoxOk 7
      ⟨757, 789, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_67 :
    m9t07q_01ab_odBoxOk 7
      ⟨789, 821, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_68 :
    m9t07q_01ab_odBoxOk 7
      ⟨821, 853, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_69 :
    m9t07q_01ab_odBoxOk 7
      ⟨853, 885, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_70 :
    m9t07q_01ab_odBoxOk 7
      ⟨885, 917, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_71 :
    m9t07q_01ab_odBoxOk 7
      ⟨917, 949, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_72 :
    m9t07q_01ab_odBoxOk 7
      ⟨949, 981, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_73 :
    m9t07q_01ab_odBoxOk 7
      ⟨981, 1013, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_74 :
    m9t07q_01ab_odBoxOk 7
      ⟨1013, 1045, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_75 :
    m9t07q_01ab_odBoxOk 7
      ⟨1045, 1077, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_76 :
    m9t07q_01ab_odBoxOk 7
      ⟨1077, 1109, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_77 :
    m9t07q_01ab_odBoxOk 7
      ⟨1109, 1141, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_78 :
    m9t07q_01ab_odBoxOk 7
      ⟨1141, 1173, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_79 :
    m9t07q_01ab_odBoxOk 7
      ⟨1173, 1237, 32, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_80 :
    m9t07q_01ab_odBoxOk 7
      ⟨1237, 1301, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_81 :
    m9t07q_01ab_odBoxOk 7
      ⟨1301, 1365, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_82 :
    m9t07q_01ab_odBoxOk 7
      ⟨1365, 1429, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_83 :
    m9t07q_01ab_odBoxOk 7
      ⟨2858, 2965, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_84 :
    m9t07q_01ab_odBoxOk 7
      ⟨2965, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_pPos m9t07q_01ab_pNeg m9t07q_01ab_pPosCol m9t07q_01ab_pNegCol
      2061 2062 5592 5594 4000 7
      48 1
      629 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_pPos m9t07q_01ab_pNeg m9t07q_01ab_pPosCol m9t07q_01ab_pNegCol
      2061 2062 5592 5594 4000 7
      48 1
      8 1 (m9t07q_01ab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_59 <|
  hr
private theorem m9t07q_01ab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_pPos m9t07q_01ab_pNeg m9t07q_01ab_pPosCol m9t07q_01ab_pNegCol
      2061 2062 5592 5594 4000 7
      48 1
      629 32 m9t07q_01ab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_od7_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_01ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_pPos m9t07q_01ab_pNeg m9t07q_01ab_pPosCol m9t07q_01ab_pNegCol
      2061 2062 5592 5594 4000 7
      48 1
      8 1 m9t07q_01ab_od7_boxes = true :=
  m9t07q_01ab_od7_ok_s0 <|
  m9t07q_01ab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
