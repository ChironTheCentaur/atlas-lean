/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_od2_0 :
    lm217bb_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_1 :
    lm217bb_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_2 :
    lm217bb_odBoxOk 2 ⟨51, 52, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_3 :
    lm217bb_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_4 :
    lm217bb_odBoxOk 2 ⟨105, 106, 32, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_5 :
    lm217bb_odBoxOk 2 ⟨212, 213, 64, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_6 :
    lm217bb_odBoxOk 2 ⟨426, 427, 128, 37, 15, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_7 :
    lm217bb_odBoxOk 2 ⟨427, 428, 128, 37, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_8 :
    lm217bb_odBoxOk 2 ⟨428, 429, 128, 37, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_9 :
    lm217bb_odBoxOk 2 ⟨429, 431, 128, 37, 15, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_10 :
    lm217bb_odBoxOk 2 ⟨431, 433, 128, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_11 :
    lm217bb_odBoxOk 2 ⟨433, 437, 128, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_12 :
    lm217bb_odBoxOk 2 ⟨437, 441, 128, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_13 :
    lm217bb_odBoxOk 2 ⟨441, 449, 128, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_14 :
    lm217bb_odBoxOk 2 ⟨449, 453, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_15 :
    lm217bb_odBoxOk 2 ⟨453, 457, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_16 :
    lm217bb_odBoxOk 2 ⟨457, 465, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_17 :
    lm217bb_odBoxOk 2 ⟨465, 473, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_18 :
    lm217bb_odBoxOk 2 ⟨473, 481, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_19 :
    lm217bb_odBoxOk 2 ⟨481, 489, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_20 :
    lm217bb_odBoxOk 2 ⟨489, 497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_21 :
    lm217bb_odBoxOk 2 ⟨497, 505, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_22 :
    lm217bb_odBoxOk 2 ⟨505, 513, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_23 :
    lm217bb_odBoxOk 2 ⟨513, 521, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_24 :
    lm217bb_odBoxOk 2 ⟨521, 537, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_25 :
    lm217bb_odBoxOk 2 ⟨537, 553, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_26 :
    lm217bb_odBoxOk 2 ⟨553, 561, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_27 :
    lm217bb_odBoxOk 2 ⟨561, 569, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_28 :
    lm217bb_odBoxOk 2 ⟨569, 577, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_29 :
    lm217bb_odBoxOk 2 ⟨577, 585, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_30 :
    lm217bb_odBoxOk 2 ⟨585, 593, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_31 :
    lm217bb_odBoxOk 2 ⟨593, 601, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_32 :
    lm217bb_odBoxOk 2 ⟨601, 609, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_33 :
    lm217bb_odBoxOk 2 ⟨609, 617, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_34 :
    lm217bb_odBoxOk 2 ⟨617, 621, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_35 :
    lm217bb_odBoxOk 2 ⟨621, 625, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_36 :
    lm217bb_odBoxOk 2 ⟨625, 629, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_37 :
    lm217bb_odBoxOk 2 ⟨629, 633, 128, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_38 :
    lm217bb_odBoxOk 2 ⟨633, 637, 128, 36, 14, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_39 :
    lm217bb_odBoxOk 2 ⟨637, 639, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_40 :
    lm217bb_odBoxOk 2 ⟨639, 643, 128, 36, 14, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_41 :
    lm217bb_odBoxOk 2 ⟨643, 647, 128, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_42 :
    lm217bb_odBoxOk 2 ⟨647, 651, 128, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_43 :
    lm217bb_odBoxOk 2 ⟨651, 655, 128, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_44 :
    lm217bb_odBoxOk 2 ⟨655, 659, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_45 :
    lm217bb_odBoxOk 2 ⟨659, 667, 128, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_46 :
    lm217bb_odBoxOk 2 ⟨667, 675, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_47 :
    lm217bb_odBoxOk 2 ⟨675, 683, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_48 :
    lm217bb_odBoxOk 2 ⟨683, 691, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_49 :
    lm217bb_odBoxOk 2 ⟨691, 707, 128, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_50 :
    lm217bb_odBoxOk 2 ⟨707, 723, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_51 :
    lm217bb_odBoxOk 2 ⟨723, 739, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_52 :
    lm217bb_odBoxOk 2 ⟨739, 755, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_53 :
    lm217bb_odBoxOk 2 ⟨755, 771, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_54 :
    lm217bb_odBoxOk 2 ⟨771, 787, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_55 :
    lm217bb_odBoxOk 2 ⟨787, 819, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_56 :
    lm217bb_odBoxOk 2 ⟨819, 851, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_57 :
    lm217bb_odBoxOk 2 ⟨851, 883, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_58 :
    lm217bb_odBoxOk 2 ⟨883, 915, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_59 :
    lm217bb_odBoxOk 2 ⟨915, 947, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_60 :
    lm217bb_odBoxOk 2 ⟨947, 979, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_61 :
    lm217bb_odBoxOk 2 ⟨979, 1011, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_62 :
    lm217bb_odBoxOk 2 ⟨1011, 1075, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_63 :
    lm217bb_odBoxOk 2 ⟨1075, 1139, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_64 :
    lm217bb_odBoxOk 2 ⟨1139, 1203, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_65 :
    lm217bb_odBoxOk 2 ⟨1203, 1267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_66 :
    lm217bb_odBoxOk 2 ⟨1267, 1331, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_67 :
    lm217bb_odBoxOk 2 ⟨1331, 1395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_68 :
    lm217bb_odBoxOk 2 ⟨1395, 1459, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_69 :
    lm217bb_odBoxOk 2 ⟨1459, 1523, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_70 :
    lm217bb_odBoxOk 2 ⟨1523, 1587, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_71 :
    lm217bb_odBoxOk 2 ⟨1587, 1715, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_72 :
    lm217bb_odBoxOk 2 ⟨1715, 1843, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_73 :
    lm217bb_odBoxOk 2 ⟨1843, 1971, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_74 :
    lm217bb_odBoxOk 2 ⟨1971, 2099, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_75 :
    lm217bb_odBoxOk 2 ⟨2099, 2227, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_76 :
    lm217bb_odBoxOk 2 ⟨2227, 2355, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_77 :
    lm217bb_odBoxOk 2 ⟨2355, 2483, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_78 :
    lm217bb_odBoxOk 2 ⟨2483, 2611, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_79 :
    lm217bb_odBoxOk 2 ⟨2611, 2739, 128, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_80 :
    lm217bb_odBoxOk 2 ⟨2739, 2867, 128, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_81 :
    lm217bb_odBoxOk 2 ⟨2867, 3123, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_82 :
    lm217bb_odBoxOk 2 ⟨3123, 3379, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_83 :
    lm217bb_odBoxOk 2 ⟨3379, 3635, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_84 :
    lm217bb_odBoxOk 2 ⟨3635, 3891, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_85 :
    lm217bb_odBoxOk 2 ⟨3891, 4147, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_86 :
    lm217bb_odBoxOk 2 ⟨4147, 4403, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_87 :
    lm217bb_odBoxOk 2 ⟨4403, 4659, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_88 :
    lm217bb_odBoxOk 2 ⟨9318, 9779, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_89 :
    lm217bb_odBoxOk 2 ⟨9779, 10240, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od2_ok_s0 {rest : List OddFastBox}
    (hr :
      checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 2
      40 1
      947 128 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 2
      40 1
      3 1 (lm217bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_59 <|
  hr
private theorem lm217bb_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 2
      40 1
      947 128 lm217bb_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od2_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem lm217bb_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 2
      40 1
      3 1 lm217bb_od2_boxes = true :=
  lm217bb_od2_ok_s0 <|
  lm217bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
