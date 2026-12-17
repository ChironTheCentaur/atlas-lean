/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51125,0.511625]x[1.32875,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m5b_35bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbba_od6_0 :
    m5b_35bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_1 :
    m5b_35bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_2 :
    m5b_35bbba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_3 :
    m5b_35bbba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_4 :
    m5b_35bbba_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_5 :
    m5b_35bbba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_6 :
    m5b_35bbba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_7 :
    m5b_35bbba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_8 :
    m5b_35bbba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_9 :
    m5b_35bbba_odBoxOk 6
      ⟨238, 239, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_10 :
    m5b_35bbba_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_11 :
    m5b_35bbba_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_12 :
    m5b_35bbba_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_13 :
    m5b_35bbba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_14 :
    m5b_35bbba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_15 :
    m5b_35bbba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_16 :
    m5b_35bbba_odBoxOk 6
      ⟨485, 487, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_17 :
    m5b_35bbba_odBoxOk 6
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_18 :
    m5b_35bbba_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_19 :
    m5b_35bbba_odBoxOk 6
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_20 :
    m5b_35bbba_odBoxOk 6
      ⟨493, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_21 :
    m5b_35bbba_odBoxOk 6
      ⟨495, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_22 :
    m5b_35bbba_odBoxOk 6
      ⟨499, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_23 :
    m5b_35bbba_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_24 :
    m5b_35bbba_odBoxOk 6
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_25 :
    m5b_35bbba_odBoxOk 6
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_26 :
    m5b_35bbba_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_27 :
    m5b_35bbba_odBoxOk 6
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_28 :
    m5b_35bbba_odBoxOk 6
      ⟨523, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_29 :
    m5b_35bbba_odBoxOk 6
      ⟨531, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_30 :
    m5b_35bbba_odBoxOk 6
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_31 :
    m5b_35bbba_odBoxOk 6
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_32 :
    m5b_35bbba_odBoxOk 6
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_33 :
    m5b_35bbba_odBoxOk 6
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_34 :
    m5b_35bbba_odBoxOk 6
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_35 :
    m5b_35bbba_odBoxOk 6
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_36 :
    m5b_35bbba_odBoxOk 6
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_37 :
    m5b_35bbba_odBoxOk 6
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_38 :
    m5b_35bbba_odBoxOk 6
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_39 :
    m5b_35bbba_odBoxOk 6
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_40 :
    m5b_35bbba_odBoxOk 6
      ⟨619, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_41 :
    m5b_35bbba_odBoxOk 6
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_42 :
    m5b_35bbba_odBoxOk 6
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_43 :
    m5b_35bbba_odBoxOk 6
      ⟨643, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_44 :
    m5b_35bbba_odBoxOk 6
      ⟨659, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_45 :
    m5b_35bbba_odBoxOk 6
      ⟨675, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_46 :
    m5b_35bbba_odBoxOk 6
      ⟨691, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_47 :
    m5b_35bbba_odBoxOk 6
      ⟨707, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_48 :
    m5b_35bbba_odBoxOk 6
      ⟨723, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_49 :
    m5b_35bbba_odBoxOk 6
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_50 :
    m5b_35bbba_odBoxOk 6
      ⟨755, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_51 :
    m5b_35bbba_odBoxOk 6
      ⟨771, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_52 :
    m5b_35bbba_odBoxOk 6
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_53 :
    m5b_35bbba_odBoxOk 6
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_54 :
    m5b_35bbba_odBoxOk 6
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_55 :
    m5b_35bbba_odBoxOk 6
      ⟨835, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_56 :
    m5b_35bbba_odBoxOk 6
      ⟨851, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_57 :
    m5b_35bbba_odBoxOk 6
      ⟨867, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_58 :
    m5b_35bbba_odBoxOk 6
      ⟨883, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_59 :
    m5b_35bbba_odBoxOk 6
      ⟨899, 915, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_60 :
    m5b_35bbba_odBoxOk 6
      ⟨915, 931, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_61 :
    m5b_35bbba_odBoxOk 6
      ⟨931, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_62 :
    m5b_35bbba_odBoxOk 6
      ⟨963, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_63 :
    m5b_35bbba_odBoxOk 6
      ⟨995, 1027, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_64 :
    m5b_35bbba_odBoxOk 6
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_65 :
    m5b_35bbba_odBoxOk 6
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_66 :
    m5b_35bbba_odBoxOk 6
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_67 :
    m5b_35bbba_odBoxOk 6
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_68 :
    m5b_35bbba_odBoxOk 6
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_69 :
    m5b_35bbba_odBoxOk 6
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_70 :
    m5b_35bbba_odBoxOk 6
      ⟨1219, 1283, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_71 :
    m5b_35bbba_odBoxOk 6
      ⟨1283, 1347, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_72 :
    m5b_35bbba_odBoxOk 6
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_73 :
    m5b_35bbba_odBoxOk 6
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_74 :
    m5b_35bbba_odBoxOk 6
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_75 :
    m5b_35bbba_odBoxOk 6
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_76 :
    m5b_35bbba_odBoxOk 6
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_77 :
    m5b_35bbba_odBoxOk 6
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_78 :
    m5b_35bbba_odBoxOk 6
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_79 :
    m5b_35bbba_odBoxOk 6
      ⟨1795, 1923, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_80 :
    m5b_35bbba_odBoxOk 6
      ⟨1923, 2051, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_81 :
    m5b_35bbba_odBoxOk 6
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_82 :
    m5b_35bbba_odBoxOk 6
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_83 :
    m5b_35bbba_odBoxOk 6
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_84 :
    m5b_35bbba_odBoxOk 6
      ⟨2435, 2563, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_85 :
    m5b_35bbba_odBoxOk 6
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_86 :
    m5b_35bbba_odBoxOk 6
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_87 :
    m5b_35bbba_odBoxOk 6
      ⟨5638, 5891, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_88 :
    m5b_35bbba_odBoxOk 6
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 6
      48 1
      915 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 6
      48 1
      7 1 (m5b_35bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_59 <|
  hr
private theorem m5b_35bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 6
      48 1
      915 64 m5b_35bbba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od6_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 6
      48 1
      7 1 m5b_35bbba_od6_boxes = true :=
  m5b_35bbba_od6_ok_s0 <|
  m5b_35bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
