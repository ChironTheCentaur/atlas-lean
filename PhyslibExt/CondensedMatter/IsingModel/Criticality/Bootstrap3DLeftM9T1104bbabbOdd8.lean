/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.404125,1.40425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t11_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbabb_od8_0 :
    m9t11_04bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_1 :
    m9t11_04bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_2 :
    m9t11_04bbabb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_3 :
    m9t11_04bbabb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_4 :
    m9t11_04bbabb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_5 :
    m9t11_04bbabb_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_6 :
    m9t11_04bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_7 :
    m9t11_04bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_8 :
    m9t11_04bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_9 :
    m9t11_04bbabb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_10 :
    m9t11_04bbabb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_11 :
    m9t11_04bbabb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_12 :
    m9t11_04bbabb_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_13 :
    m9t11_04bbabb_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_14 :
    m9t11_04bbabb_odBoxOk 8
      ⟨315, 316, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_15 :
    m9t11_04bbabb_odBoxOk 8
      ⟨632, 633, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_16 :
    m9t11_04bbabb_odBoxOk 8
      ⟨633, 634, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_17 :
    m9t11_04bbabb_odBoxOk 8
      ⟨634, 635, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_18 :
    m9t11_04bbabb_odBoxOk 8
      ⟨635, 636, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_19 :
    m9t11_04bbabb_odBoxOk 8
      ⟨636, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_20 :
    m9t11_04bbabb_odBoxOk 8
      ⟨637, 638, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_21 :
    m9t11_04bbabb_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_22 :
    m9t11_04bbabb_odBoxOk 8
      ⟨639, 641, 64, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_23 :
    m9t11_04bbabb_odBoxOk 8
      ⟨641, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_24 :
    m9t11_04bbabb_odBoxOk 8
      ⟨643, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_25 :
    m9t11_04bbabb_odBoxOk 8
      ⟨645, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_26 :
    m9t11_04bbabb_odBoxOk 8
      ⟨647, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_27 :
    m9t11_04bbabb_odBoxOk 8
      ⟨649, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_28 :
    m9t11_04bbabb_odBoxOk 8
      ⟨651, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_29 :
    m9t11_04bbabb_odBoxOk 8
      ⟨655, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_30 :
    m9t11_04bbabb_odBoxOk 8
      ⟨659, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_31 :
    m9t11_04bbabb_odBoxOk 8
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_32 :
    m9t11_04bbabb_odBoxOk 8
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_33 :
    m9t11_04bbabb_odBoxOk 8
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_34 :
    m9t11_04bbabb_odBoxOk 8
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_35 :
    m9t11_04bbabb_odBoxOk 8
      ⟨679, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_36 :
    m9t11_04bbabb_odBoxOk 8
      ⟨687, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_37 :
    m9t11_04bbabb_odBoxOk 8
      ⟨695, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_38 :
    m9t11_04bbabb_odBoxOk 8
      ⟨703, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_39 :
    m9t11_04bbabb_odBoxOk 8
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_40 :
    m9t11_04bbabb_odBoxOk 8
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_41 :
    m9t11_04bbabb_odBoxOk 8
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_42 :
    m9t11_04bbabb_odBoxOk 8
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_43 :
    m9t11_04bbabb_odBoxOk 8
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_44 :
    m9t11_04bbabb_odBoxOk 8
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_45 :
    m9t11_04bbabb_odBoxOk 8
      ⟨759, 775, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_46 :
    m9t11_04bbabb_odBoxOk 8
      ⟨775, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_47 :
    m9t11_04bbabb_odBoxOk 8
      ⟨791, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_48 :
    m9t11_04bbabb_odBoxOk 8
      ⟨807, 823, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_49 :
    m9t11_04bbabb_odBoxOk 8
      ⟨823, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_50 :
    m9t11_04bbabb_odBoxOk 8
      ⟨839, 855, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_51 :
    m9t11_04bbabb_odBoxOk 8
      ⟨855, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_52 :
    m9t11_04bbabb_odBoxOk 8
      ⟨871, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_53 :
    m9t11_04bbabb_odBoxOk 8
      ⟨887, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_54 :
    m9t11_04bbabb_odBoxOk 8
      ⟨903, 919, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_55 :
    m9t11_04bbabb_odBoxOk 8
      ⟨919, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_56 :
    m9t11_04bbabb_odBoxOk 8
      ⟨935, 967, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_57 :
    m9t11_04bbabb_odBoxOk 8
      ⟨967, 999, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_58 :
    m9t11_04bbabb_odBoxOk 8
      ⟨999, 1031, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_59 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_60 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_61 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_62 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_63 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_64 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_65 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_66 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1255, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_67 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1287, 1351, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_68 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1351, 1415, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_69 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_70 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_71 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_72 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_73 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1671, 1735, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_74 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_75 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_76 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_77 :
    m9t11_04bbabb_odBoxOk 8
      ⟨1927, 2055, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_78 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2055, 2183, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_79 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2183, 2311, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_80 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_81 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_82 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2567, 2695, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_83 :
    m9t11_04bbabb_odBoxOk 8
      ⟨2695, 2823, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_84 :
    m9t11_04bbabb_odBoxOk 8
      ⟨5646, 5895, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_85 :
    m9t11_04bbabb_odBoxOk 8
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 8
      48 1
      1063 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 8
      48 1
      9 1 (m9t11_04bbabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_59 <|
  hr
private theorem m9t11_04bbabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 8
      48 1
      1063 64 m9t11_04bbabb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbabb_od8_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbabb_pPos m9t11_04bbabb_pNeg m9t11_04bbabb_pPosCol m9t11_04bbabb_pNegCol
      4135 4136 11233 11234 8000 8
      48 1
      9 1 m9t11_04bbabb_od8_boxes = true :=
  m9t11_04bbabb_od8_ok_s0 <|
  m9t11_04bbabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
