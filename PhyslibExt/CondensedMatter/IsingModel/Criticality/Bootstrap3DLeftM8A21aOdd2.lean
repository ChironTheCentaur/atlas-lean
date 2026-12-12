/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A21aCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.517]x[1.225,1.2275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8a_21a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_21a_od2_0 :
    m8a_21a_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_1 :
    m8a_21a_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_2 :
    m8a_21a_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_3 :
    m8a_21a_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_4 :
    m8a_21a_odBoxOk 2
      ⟨103, 104, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_5 :
    m8a_21a_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_6 :
    m8a_21a_odBoxOk 2
      ⟨105, 106, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_7 :
    m8a_21a_odBoxOk 2
      ⟨212, 213, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_8 :
    m8a_21a_odBoxOk 2
      ⟨213, 214, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_9 :
    m8a_21a_odBoxOk 2
      ⟨214, 215, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_10 :
    m8a_21a_odBoxOk 2
      ⟨430, 431, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_11 :
    m8a_21a_odBoxOk 2
      ⟨431, 432, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_12 :
    m8a_21a_odBoxOk 2
      ⟨432, 433, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_13 :
    m8a_21a_odBoxOk 2
      ⟨433, 434, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_14 :
    m8a_21a_odBoxOk 2
      ⟨434, 435, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_15 :
    m8a_21a_odBoxOk 2
      ⟨435, 437, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_16 :
    m8a_21a_odBoxOk 2
      ⟨437, 439, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_17 :
    m8a_21a_odBoxOk 2
      ⟨439, 441, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_18 :
    m8a_21a_odBoxOk 2
      ⟨441, 445, 128, 45, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_19 :
    m8a_21a_odBoxOk 2
      ⟨445, 449, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_20 :
    m8a_21a_odBoxOk 2
      ⟨449, 451, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_21 :
    m8a_21a_odBoxOk 2
      ⟨451, 453, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_22 :
    m8a_21a_odBoxOk 2
      ⟨453, 455, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_23 :
    m8a_21a_odBoxOk 2
      ⟨455, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_24 :
    m8a_21a_odBoxOk 2
      ⟨459, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_25 :
    m8a_21a_odBoxOk 2
      ⟨463, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_26 :
    m8a_21a_odBoxOk 2
      ⟨467, 471, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_27 :
    m8a_21a_odBoxOk 2
      ⟨471, 475, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_28 :
    m8a_21a_odBoxOk 2
      ⟨475, 479, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_29 :
    m8a_21a_odBoxOk 2
      ⟨479, 483, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_30 :
    m8a_21a_odBoxOk 2
      ⟨483, 487, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_31 :
    m8a_21a_odBoxOk 2
      ⟨487, 491, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_32 :
    m8a_21a_odBoxOk 2
      ⟨491, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_33 :
    m8a_21a_odBoxOk 2
      ⟨499, 507, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_34 :
    m8a_21a_odBoxOk 2
      ⟨507, 515, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_35 :
    m8a_21a_odBoxOk 2
      ⟨515, 523, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_36 :
    m8a_21a_odBoxOk 2
      ⟨523, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_37 :
    m8a_21a_odBoxOk 2
      ⟨531, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_38 :
    m8a_21a_odBoxOk 2
      ⟨539, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_39 :
    m8a_21a_odBoxOk 2
      ⟨547, 555, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_40 :
    m8a_21a_odBoxOk 2
      ⟨555, 563, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_41 :
    m8a_21a_odBoxOk 2
      ⟨563, 571, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_42 :
    m8a_21a_odBoxOk 2
      ⟨571, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_43 :
    m8a_21a_odBoxOk 2
      ⟨579, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_44 :
    m8a_21a_odBoxOk 2
      ⟨587, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_45 :
    m8a_21a_odBoxOk 2
      ⟨595, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_46 :
    m8a_21a_odBoxOk 2
      ⟨603, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_47 :
    m8a_21a_odBoxOk 2
      ⟨611, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_48 :
    m8a_21a_odBoxOk 2
      ⟨619, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_49 :
    m8a_21a_odBoxOk 2
      ⟨627, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_50 :
    m8a_21a_odBoxOk 2
      ⟨635, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_51 :
    m8a_21a_odBoxOk 2
      ⟨643, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_52 :
    m8a_21a_odBoxOk 2
      ⟨651, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_53 :
    m8a_21a_odBoxOk 2
      ⟨659, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_54 :
    m8a_21a_odBoxOk 2
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_55 :
    m8a_21a_odBoxOk 2
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_56 :
    m8a_21a_odBoxOk 2
      ⟨683, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_57 :
    m8a_21a_odBoxOk 2
      ⟨691, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_58 :
    m8a_21a_odBoxOk 2
      ⟨707, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_59 :
    m8a_21a_odBoxOk 2
      ⟨723, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_60 :
    m8a_21a_odBoxOk 2
      ⟨739, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_61 :
    m8a_21a_odBoxOk 2
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_62 :
    m8a_21a_odBoxOk 2
      ⟨771, 787, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_63 :
    m8a_21a_odBoxOk 2
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_64 :
    m8a_21a_odBoxOk 2
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_65 :
    m8a_21a_odBoxOk 2
      ⟨819, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_66 :
    m8a_21a_odBoxOk 2
      ⟨851, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_67 :
    m8a_21a_odBoxOk 2
      ⟨883, 915, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_68 :
    m8a_21a_odBoxOk 2
      ⟨915, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_69 :
    m8a_21a_odBoxOk 2
      ⟨947, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_70 :
    m8a_21a_odBoxOk 2
      ⟨979, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_71 :
    m8a_21a_odBoxOk 2
      ⟨1011, 1043, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_72 :
    m8a_21a_odBoxOk 2
      ⟨1043, 1075, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_73 :
    m8a_21a_odBoxOk 2
      ⟨1075, 1107, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_74 :
    m8a_21a_odBoxOk 2
      ⟨1107, 1171, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_75 :
    m8a_21a_odBoxOk 2
      ⟨1171, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_76 :
    m8a_21a_odBoxOk 2
      ⟨1235, 1299, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_77 :
    m8a_21a_odBoxOk 2
      ⟨1299, 1363, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_78 :
    m8a_21a_odBoxOk 2
      ⟨1363, 1427, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_79 :
    m8a_21a_odBoxOk 2
      ⟨1427, 1491, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_80 :
    m8a_21a_odBoxOk 2
      ⟨1491, 1555, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_81 :
    m8a_21a_odBoxOk 2
      ⟨1555, 1619, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_82 :
    m8a_21a_odBoxOk 2
      ⟨1619, 1747, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_83 :
    m8a_21a_odBoxOk 2
      ⟨1747, 1875, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_84 :
    m8a_21a_odBoxOk 2
      ⟨1875, 2003, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_85 :
    m8a_21a_odBoxOk 2
      ⟨2003, 2131, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_86 :
    m8a_21a_odBoxOk 2
      ⟨2131, 2259, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_87 :
    m8a_21a_odBoxOk 2
      ⟨2259, 2387, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_88 :
    m8a_21a_odBoxOk 2
      ⟨2387, 2515, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_89 :
    m8a_21a_odBoxOk 2
      ⟨2515, 2643, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_90 :
    m8a_21a_odBoxOk 2
      ⟨2643, 2899, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_91 :
    m8a_21a_odBoxOk 2
      ⟨2899, 3155, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_92 :
    m8a_21a_odBoxOk 2
      ⟨3155, 3411, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_93 :
    m8a_21a_odBoxOk 2
      ⟨3411, 3667, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_94 :
    m8a_21a_odBoxOk 2
      ⟨3667, 3923, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_95 :
    m8a_21a_odBoxOk 2
      ⟨3923, 4179, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_96 :
    m8a_21a_odBoxOk 2
      ⟨4179, 4435, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_97 :
    m8a_21a_odBoxOk 2
      ⟨4435, 4947, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_98 :
    m8a_21a_odBoxOk 2
      ⟨4947, 5459, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_99 :
    m8a_21a_odBoxOk 2
      ⟨5459, 5971, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_100 :
    m8a_21a_odBoxOk 2
      ⟨5971, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_21a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_21a_pPos m8a_21a_pNeg m8a_21a_pPosCol m8a_21a_pNegCol
      1032 1034 2450 2455 2000 2
      48 1
      739 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_21a_pPos m8a_21a_pNeg m8a_21a_pPosCol m8a_21a_pNegCol
      1032 1034 2450 2455 2000 2
      48 1
      3 1 (m8a_21a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_59 <|
  hr
private theorem m8a_21a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_21a_pPos m8a_21a_pNeg m8a_21a_pPosCol m8a_21a_pNegCol
      1032 1034 2450 2455 2000 2
      48 1
      739 128 m8a_21a_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_21a_od2_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_21a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_21a_pPos m8a_21a_pNeg m8a_21a_pPosCol m8a_21a_pNegCol
      1032 1034 2450 2455 2000 2
      48 1
      3 1 m8a_21a_od2_boxes = true :=
  m8a_21a_od2_ok_s0 <|
  m8a_21a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
