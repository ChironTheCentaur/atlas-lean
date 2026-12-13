/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07aCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.51805]x[1.390688,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5bh_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07a_od7_0 :
    b5bh_07a_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_1 :
    b5bh_07a_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_2 :
    b5bh_07a_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_3 :
    b5bh_07a_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_4 :
    b5bh_07a_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_5 :
    b5bh_07a_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_6 :
    b5bh_07a_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_7 :
    b5bh_07a_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_8 :
    b5bh_07a_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_9 :
    b5bh_07a_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_10 :
    b5bh_07a_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_11 :
    b5bh_07a_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_12 :
    b5bh_07a_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_13 :
    b5bh_07a_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_14 :
    b5bh_07a_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_15 :
    b5bh_07a_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_16 :
    b5bh_07a_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_17 :
    b5bh_07a_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_18 :
    b5bh_07a_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_19 :
    b5bh_07a_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_20 :
    b5bh_07a_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_21 :
    b5bh_07a_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_22 :
    b5bh_07a_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_23 :
    b5bh_07a_odBoxOk 7
      ⟨285, 286, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_24 :
    b5bh_07a_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_25 :
    b5bh_07a_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_26 :
    b5bh_07a_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_27 :
    b5bh_07a_odBoxOk 7
      ⟨289, 291, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_28 :
    b5bh_07a_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_29 :
    b5bh_07a_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_30 :
    b5bh_07a_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_31 :
    b5bh_07a_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_32 :
    b5bh_07a_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_33 :
    b5bh_07a_odBoxOk 7
      ⟨301, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_34 :
    b5bh_07a_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_35 :
    b5bh_07a_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_36 :
    b5bh_07a_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_37 :
    b5bh_07a_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_38 :
    b5bh_07a_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_39 :
    b5bh_07a_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_40 :
    b5bh_07a_odBoxOk 7
      ⟨329, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_41 :
    b5bh_07a_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_42 :
    b5bh_07a_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_43 :
    b5bh_07a_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_44 :
    b5bh_07a_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_45 :
    b5bh_07a_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_46 :
    b5bh_07a_odBoxOk 7
      ⟨377, 385, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_47 :
    b5bh_07a_odBoxOk 7
      ⟨385, 393, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_48 :
    b5bh_07a_odBoxOk 7
      ⟨393, 401, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_49 :
    b5bh_07a_odBoxOk 7
      ⟨401, 409, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_50 :
    b5bh_07a_odBoxOk 7
      ⟨409, 425, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_51 :
    b5bh_07a_odBoxOk 7
      ⟨425, 441, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_52 :
    b5bh_07a_odBoxOk 7
      ⟨441, 457, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_53 :
    b5bh_07a_odBoxOk 7
      ⟨457, 473, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_54 :
    b5bh_07a_odBoxOk 7
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_55 :
    b5bh_07a_odBoxOk 7
      ⟨489, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_56 :
    b5bh_07a_odBoxOk 7
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_57 :
    b5bh_07a_odBoxOk 7
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_58 :
    b5bh_07a_odBoxOk 7
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_59 :
    b5bh_07a_odBoxOk 7
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_60 :
    b5bh_07a_odBoxOk 7
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_61 :
    b5bh_07a_odBoxOk 7
      ⟨585, 601, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_62 :
    b5bh_07a_odBoxOk 7
      ⟨601, 617, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_63 :
    b5bh_07a_odBoxOk 7
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_64 :
    b5bh_07a_odBoxOk 7
      ⟨633, 665, 32, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_65 :
    b5bh_07a_odBoxOk 7
      ⟨665, 697, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_66 :
    b5bh_07a_odBoxOk 7
      ⟨697, 729, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_67 :
    b5bh_07a_odBoxOk 7
      ⟨729, 761, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_68 :
    b5bh_07a_odBoxOk 7
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_69 :
    b5bh_07a_odBoxOk 7
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_70 :
    b5bh_07a_odBoxOk 7
      ⟨825, 857, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_71 :
    b5bh_07a_odBoxOk 7
      ⟨857, 889, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_72 :
    b5bh_07a_odBoxOk 7
      ⟨889, 921, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_73 :
    b5bh_07a_odBoxOk 7
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_74 :
    b5bh_07a_odBoxOk 7
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_75 :
    b5bh_07a_odBoxOk 7
      ⟨985, 1049, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_76 :
    b5bh_07a_odBoxOk 7
      ⟨1049, 1113, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_77 :
    b5bh_07a_odBoxOk 7
      ⟨1113, 1177, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_78 :
    b5bh_07a_odBoxOk 7
      ⟨1177, 1241, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_79 :
    b5bh_07a_odBoxOk 7
      ⟨1241, 1305, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_80 :
    b5bh_07a_odBoxOk 7
      ⟨1305, 1369, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_81 :
    b5bh_07a_odBoxOk 7
      ⟨1369, 1433, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_82 :
    b5bh_07a_odBoxOk 7
      ⟨1433, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 7
      48 1
      569 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 7
      48 1
      8 1 (b5bh_07a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_59 <|
  hr
private theorem b5bh_07a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 7
      48 1
      569 32 b5bh_07a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od7_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 7
      48 1
      8 1 b5bh_07a_od7_boxes = true :=
  b5bh_07a_od7_ok_s0 <|
  b5bh_07a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
