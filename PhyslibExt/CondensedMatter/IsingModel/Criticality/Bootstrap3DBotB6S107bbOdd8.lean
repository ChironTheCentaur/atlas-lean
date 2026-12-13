/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bbCore

/-!
# Mixed Odd Chunk 8 for `[0.518225,0.5184]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6s1_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07bb_od8_0 :
    b6s1_07bb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_1 :
    b6s1_07bb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_2 :
    b6s1_07bb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_3 :
    b6s1_07bb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_4 :
    b6s1_07bb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_5 :
    b6s1_07bb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_6 :
    b6s1_07bb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_7 :
    b6s1_07bb_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_8 :
    b6s1_07bb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_9 :
    b6s1_07bb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_10 :
    b6s1_07bb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_11 :
    b6s1_07bb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_12 :
    b6s1_07bb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_13 :
    b6s1_07bb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_14 :
    b6s1_07bb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_15 :
    b6s1_07bb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_16 :
    b6s1_07bb_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_17 :
    b6s1_07bb_odBoxOk 8
      ⟨324, 325, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_18 :
    b6s1_07bb_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_19 :
    b6s1_07bb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_20 :
    b6s1_07bb_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_21 :
    b6s1_07bb_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_22 :
    b6s1_07bb_odBoxOk 8
      ⟨327, 328, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_23 :
    b6s1_07bb_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_24 :
    b6s1_07bb_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_25 :
    b6s1_07bb_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_26 :
    b6s1_07bb_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_27 :
    b6s1_07bb_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_28 :
    b6s1_07bb_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_29 :
    b6s1_07bb_odBoxOk 8
      ⟨167, 168, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_30 :
    b6s1_07bb_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_31 :
    b6s1_07bb_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_32 :
    b6s1_07bb_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_33 :
    b6s1_07bb_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_34 :
    b6s1_07bb_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_35 :
    b6s1_07bb_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_36 :
    b6s1_07bb_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_37 :
    b6s1_07bb_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_38 :
    b6s1_07bb_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_39 :
    b6s1_07bb_odBoxOk 8
      ⟨177, 179, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_40 :
    b6s1_07bb_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_41 :
    b6s1_07bb_odBoxOk 8
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_42 :
    b6s1_07bb_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_43 :
    b6s1_07bb_odBoxOk 8
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_44 :
    b6s1_07bb_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_45 :
    b6s1_07bb_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_46 :
    b6s1_07bb_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_47 :
    b6s1_07bb_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_48 :
    b6s1_07bb_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_49 :
    b6s1_07bb_odBoxOk 8
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_50 :
    b6s1_07bb_odBoxOk 8
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_51 :
    b6s1_07bb_odBoxOk 8
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_52 :
    b6s1_07bb_odBoxOk 8
      ⟨203, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_53 :
    b6s1_07bb_odBoxOk 8
      ⟨205, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_54 :
    b6s1_07bb_odBoxOk 8
      ⟨207, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_55 :
    b6s1_07bb_odBoxOk 8
      ⟨209, 213, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_56 :
    b6s1_07bb_odBoxOk 8
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_57 :
    b6s1_07bb_odBoxOk 8
      ⟨217, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_58 :
    b6s1_07bb_odBoxOk 8
      ⟨221, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_59 :
    b6s1_07bb_odBoxOk 8
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_60 :
    b6s1_07bb_odBoxOk 8
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_61 :
    b6s1_07bb_odBoxOk 8
      ⟨233, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_62 :
    b6s1_07bb_odBoxOk 8
      ⟨237, 241, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_63 :
    b6s1_07bb_odBoxOk 8
      ⟨241, 245, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_64 :
    b6s1_07bb_odBoxOk 8
      ⟨245, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_65 :
    b6s1_07bb_odBoxOk 8
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_66 :
    b6s1_07bb_odBoxOk 8
      ⟨253, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_67 :
    b6s1_07bb_odBoxOk 8
      ⟨257, 265, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_68 :
    b6s1_07bb_odBoxOk 8
      ⟨265, 273, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_69 :
    b6s1_07bb_odBoxOk 8
      ⟨273, 281, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_70 :
    b6s1_07bb_odBoxOk 8
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_71 :
    b6s1_07bb_odBoxOk 8
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_72 :
    b6s1_07bb_odBoxOk 8
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_73 :
    b6s1_07bb_odBoxOk 8
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_74 :
    b6s1_07bb_odBoxOk 8
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_75 :
    b6s1_07bb_odBoxOk 8
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_76 :
    b6s1_07bb_odBoxOk 8
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_77 :
    b6s1_07bb_odBoxOk 8
      ⟨337, 345, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_78 :
    b6s1_07bb_odBoxOk 8
      ⟨345, 361, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_79 :
    b6s1_07bb_odBoxOk 8
      ⟨361, 377, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_80 :
    b6s1_07bb_odBoxOk 8
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_81 :
    b6s1_07bb_odBoxOk 8
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_82 :
    b6s1_07bb_odBoxOk 8
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_83 :
    b6s1_07bb_odBoxOk 8
      ⟨425, 441, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_84 :
    b6s1_07bb_odBoxOk 8
      ⟨441, 457, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_85 :
    b6s1_07bb_odBoxOk 8
      ⟨457, 473, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_86 :
    b6s1_07bb_odBoxOk 8
      ⟨473, 489, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_87 :
    b6s1_07bb_odBoxOk 8
      ⟨489, 505, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_88 :
    b6s1_07bb_odBoxOk 8
      ⟨505, 521, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_89 :
    b6s1_07bb_odBoxOk 8
      ⟨521, 537, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_90 :
    b6s1_07bb_odBoxOk 8
      ⟨537, 569, 16, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_91 :
    b6s1_07bb_odBoxOk 8
      ⟨569, 601, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_92 :
    b6s1_07bb_odBoxOk 8
      ⟨601, 633, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_93 :
    b6s1_07bb_odBoxOk 8
      ⟨633, 665, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_94 :
    b6s1_07bb_odBoxOk 8
      ⟨665, 697, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_95 :
    b6s1_07bb_odBoxOk 8
      ⟨697, 729, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_96 :
    b6s1_07bb_odBoxOk 8
      ⟨729, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 8
      48 1
      229 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 8
      48 1
      9 1 (b6s1_07bb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_59 <|
  hr
private theorem b6s1_07bb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 8
      48 1
      229 16 b6s1_07bb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od8_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07bb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 8
      48 1
      9 1 b6s1_07bb_od8_boxes = true :=
  b6s1_07bb_od8_ok_s0 <|
  b6s1_07bb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
