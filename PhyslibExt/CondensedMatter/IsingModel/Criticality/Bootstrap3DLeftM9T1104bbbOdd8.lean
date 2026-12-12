/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.40425,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t11_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbb_od8_0 :
    m9t11_04bbb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_1 :
    m9t11_04bbb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_2 :
    m9t11_04bbb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_3 :
    m9t11_04bbb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_4 :
    m9t11_04bbb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_5 :
    m9t11_04bbb_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_6 :
    m9t11_04bbb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_7 :
    m9t11_04bbb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_8 :
    m9t11_04bbb_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_9 :
    m9t11_04bbb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_10 :
    m9t11_04bbb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_11 :
    m9t11_04bbb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_12 :
    m9t11_04bbb_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_13 :
    m9t11_04bbb_odBoxOk 8
      ⟨314, 315, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_14 :
    m9t11_04bbb_odBoxOk 8
      ⟨315, 316, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_15 :
    m9t11_04bbb_odBoxOk 8
      ⟨632, 633, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_16 :
    m9t11_04bbb_odBoxOk 8
      ⟨633, 634, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_17 :
    m9t11_04bbb_odBoxOk 8
      ⟨634, 635, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_18 :
    m9t11_04bbb_odBoxOk 8
      ⟨635, 636, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_19 :
    m9t11_04bbb_odBoxOk 8
      ⟨636, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_20 :
    m9t11_04bbb_odBoxOk 8
      ⟨637, 638, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_21 :
    m9t11_04bbb_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_22 :
    m9t11_04bbb_odBoxOk 8
      ⟨639, 640, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_23 :
    m9t11_04bbb_odBoxOk 8
      ⟨320, 321, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_24 :
    m9t11_04bbb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_25 :
    m9t11_04bbb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_26 :
    m9t11_04bbb_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_27 :
    m9t11_04bbb_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_28 :
    m9t11_04bbb_odBoxOk 8
      ⟨325, 327, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_29 :
    m9t11_04bbb_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_30 :
    m9t11_04bbb_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_31 :
    m9t11_04bbb_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_32 :
    m9t11_04bbb_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_33 :
    m9t11_04bbb_odBoxOk 8
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_34 :
    m9t11_04bbb_odBoxOk 8
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_35 :
    m9t11_04bbb_odBoxOk 8
      ⟨339, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_36 :
    m9t11_04bbb_odBoxOk 8
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_37 :
    m9t11_04bbb_odBoxOk 8
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_38 :
    m9t11_04bbb_odBoxOk 8
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_39 :
    m9t11_04bbb_odBoxOk 8
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_40 :
    m9t11_04bbb_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_41 :
    m9t11_04bbb_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_42 :
    m9t11_04bbb_odBoxOk 8
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_43 :
    m9t11_04bbb_odBoxOk 8
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_44 :
    m9t11_04bbb_odBoxOk 8
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_45 :
    m9t11_04bbb_odBoxOk 8
      ⟨379, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_46 :
    m9t11_04bbb_odBoxOk 8
      ⟨387, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_47 :
    m9t11_04bbb_odBoxOk 8
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_48 :
    m9t11_04bbb_odBoxOk 8
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_49 :
    m9t11_04bbb_odBoxOk 8
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_50 :
    m9t11_04bbb_odBoxOk 8
      ⟨419, 427, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_51 :
    m9t11_04bbb_odBoxOk 8
      ⟨427, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_52 :
    m9t11_04bbb_odBoxOk 8
      ⟨435, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_53 :
    m9t11_04bbb_odBoxOk 8
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_54 :
    m9t11_04bbb_odBoxOk 8
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_55 :
    m9t11_04bbb_odBoxOk 8
      ⟨459, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_56 :
    m9t11_04bbb_odBoxOk 8
      ⟨467, 483, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_57 :
    m9t11_04bbb_odBoxOk 8
      ⟨483, 499, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_58 :
    m9t11_04bbb_odBoxOk 8
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_59 :
    m9t11_04bbb_odBoxOk 8
      ⟨515, 531, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_60 :
    m9t11_04bbb_odBoxOk 8
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_61 :
    m9t11_04bbb_odBoxOk 8
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_62 :
    m9t11_04bbb_odBoxOk 8
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_63 :
    m9t11_04bbb_odBoxOk 8
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_64 :
    m9t11_04bbb_odBoxOk 8
      ⟨595, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_65 :
    m9t11_04bbb_odBoxOk 8
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_66 :
    m9t11_04bbb_odBoxOk 8
      ⟨627, 643, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_67 :
    m9t11_04bbb_odBoxOk 8
      ⟨643, 675, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_68 :
    m9t11_04bbb_odBoxOk 8
      ⟨675, 707, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_69 :
    m9t11_04bbb_odBoxOk 8
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_70 :
    m9t11_04bbb_odBoxOk 8
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_71 :
    m9t11_04bbb_odBoxOk 8
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_72 :
    m9t11_04bbb_odBoxOk 8
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_73 :
    m9t11_04bbb_odBoxOk 8
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_74 :
    m9t11_04bbb_odBoxOk 8
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_75 :
    m9t11_04bbb_odBoxOk 8
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_76 :
    m9t11_04bbb_odBoxOk 8
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_77 :
    m9t11_04bbb_odBoxOk 8
      ⟨963, 1027, 32, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_78 :
    m9t11_04bbb_odBoxOk 8
      ⟨1027, 1091, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_79 :
    m9t11_04bbb_odBoxOk 8
      ⟨1091, 1155, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_80 :
    m9t11_04bbb_odBoxOk 8
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_81 :
    m9t11_04bbb_odBoxOk 8
      ⟨1219, 1283, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_82 :
    m9t11_04bbb_odBoxOk 8
      ⟨1283, 1347, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_83 :
    m9t11_04bbb_odBoxOk 8
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_84 :
    m9t11_04bbb_odBoxOk 8
      ⟨2822, 2947, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_85 :
    m9t11_04bbb_odBoxOk 8
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 8
      48 1
      531 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 8
      48 1
      9 1 (m9t11_04bbb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_59 <|
  hr
private theorem m9t11_04bbb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 8
      48 1
      531 32 m9t11_04bbb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od8_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 8
      48 1
      9 1 m9t11_04bbb_od8_boxes = true :=
  m9t11_04bbb_od8_ok_s0 <|
  m9t11_04bbb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
