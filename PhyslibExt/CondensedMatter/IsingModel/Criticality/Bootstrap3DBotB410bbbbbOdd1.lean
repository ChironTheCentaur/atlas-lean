/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od1_0 :
    b4_10bbbbb_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_1 :
    b4_10bbbbb_odBoxOk 1
      ⟨129, 131, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_2 :
    b4_10bbbbb_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_3 :
    b4_10bbbbb_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_4 :
    b4_10bbbbb_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_5 :
    b4_10bbbbb_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_6 :
    b4_10bbbbb_odBoxOk 1
      ⟨159, 167, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_7 :
    b4_10bbbbb_odBoxOk 1
      ⟨167, 175, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_8 :
    b4_10bbbbb_odBoxOk 1
      ⟨175, 183, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_9 :
    b4_10bbbbb_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_10 :
    b4_10bbbbb_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_11 :
    b4_10bbbbb_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_12 :
    b4_10bbbbb_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_13 :
    b4_10bbbbb_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_14 :
    b4_10bbbbb_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_15 :
    b4_10bbbbb_odBoxOk 1
      ⟨231, 239, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_16 :
    b4_10bbbbb_odBoxOk 1
      ⟨239, 247, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_17 :
    b4_10bbbbb_odBoxOk 1
      ⟨247, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_18 :
    b4_10bbbbb_odBoxOk 1
      ⟨255, 263, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_19 :
    b4_10bbbbb_odBoxOk 1
      ⟨263, 271, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_20 :
    b4_10bbbbb_odBoxOk 1
      ⟨271, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_21 :
    b4_10bbbbb_odBoxOk 1
      ⟨279, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_22 :
    b4_10bbbbb_odBoxOk 1
      ⟨283, 287, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_23 :
    b4_10bbbbb_odBoxOk 1
      ⟨287, 291, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_24 :
    b4_10bbbbb_odBoxOk 1
      ⟨291, 295, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_25 :
    b4_10bbbbb_odBoxOk 1
      ⟨295, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_26 :
    b4_10bbbbb_odBoxOk 1
      ⟨299, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_27 :
    b4_10bbbbb_odBoxOk 1
      ⟨303, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_28 :
    b4_10bbbbb_odBoxOk 1
      ⟨307, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_29 :
    b4_10bbbbb_odBoxOk 1
      ⟨311, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_30 :
    b4_10bbbbb_odBoxOk 1
      ⟨315, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_31 :
    b4_10bbbbb_odBoxOk 1
      ⟨319, 323, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_32 :
    b4_10bbbbb_odBoxOk 1
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_33 :
    b4_10bbbbb_odBoxOk 1
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_34 :
    b4_10bbbbb_odBoxOk 1
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_35 :
    b4_10bbbbb_odBoxOk 1
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_36 :
    b4_10bbbbb_odBoxOk 1
      ⟨339, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_37 :
    b4_10bbbbb_odBoxOk 1
      ⟨347, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_38 :
    b4_10bbbbb_odBoxOk 1
      ⟨355, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_39 :
    b4_10bbbbb_odBoxOk 1
      ⟨363, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_40 :
    b4_10bbbbb_odBoxOk 1
      ⟨371, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_41 :
    b4_10bbbbb_odBoxOk 1
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_42 :
    b4_10bbbbb_odBoxOk 1
      ⟨387, 395, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_43 :
    b4_10bbbbb_odBoxOk 1
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_44 :
    b4_10bbbbb_odBoxOk 1
      ⟨403, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_45 :
    b4_10bbbbb_odBoxOk 1
      ⟨419, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_46 :
    b4_10bbbbb_odBoxOk 1
      ⟨435, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_47 :
    b4_10bbbbb_odBoxOk 1
      ⟨451, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_48 :
    b4_10bbbbb_odBoxOk 1
      ⟨467, 483, 64, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_49 :
    b4_10bbbbb_odBoxOk 1
      ⟨483, 499, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_50 :
    b4_10bbbbb_odBoxOk 1
      ⟨499, 515, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_51 :
    b4_10bbbbb_odBoxOk 1
      ⟨515, 531, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_52 :
    b4_10bbbbb_odBoxOk 1
      ⟨531, 547, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_53 :
    b4_10bbbbb_odBoxOk 1
      ⟨547, 563, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_54 :
    b4_10bbbbb_odBoxOk 1
      ⟨563, 579, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_55 :
    b4_10bbbbb_odBoxOk 1
      ⟨579, 595, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_56 :
    b4_10bbbbb_odBoxOk 1
      ⟨595, 611, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_57 :
    b4_10bbbbb_odBoxOk 1
      ⟨611, 627, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_58 :
    b4_10bbbbb_odBoxOk 1
      ⟨627, 643, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_59 :
    b4_10bbbbb_odBoxOk 1
      ⟨643, 659, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_60 :
    b4_10bbbbb_odBoxOk 1
      ⟨659, 675, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_61 :
    b4_10bbbbb_odBoxOk 1
      ⟨675, 691, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_62 :
    b4_10bbbbb_odBoxOk 1
      ⟨691, 707, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_63 :
    b4_10bbbbb_odBoxOk 1
      ⟨707, 723, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_64 :
    b4_10bbbbb_odBoxOk 1
      ⟨723, 739, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_65 :
    b4_10bbbbb_odBoxOk 1
      ⟨739, 755, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_66 :
    b4_10bbbbb_odBoxOk 1
      ⟨755, 771, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_67 :
    b4_10bbbbb_odBoxOk 1
      ⟨771, 787, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_68 :
    b4_10bbbbb_odBoxOk 1
      ⟨787, 803, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_69 :
    b4_10bbbbb_odBoxOk 1
      ⟨803, 819, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_70 :
    b4_10bbbbb_odBoxOk 1
      ⟨819, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_71 :
    b4_10bbbbb_odBoxOk 1
      ⟨835, 851, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_72 :
    b4_10bbbbb_odBoxOk 1
      ⟨851, 867, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_73 :
    b4_10bbbbb_odBoxOk 1
      ⟨867, 899, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_74 :
    b4_10bbbbb_odBoxOk 1
      ⟨899, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_75 :
    b4_10bbbbb_odBoxOk 1
      ⟨931, 963, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_76 :
    b4_10bbbbb_odBoxOk 1
      ⟨963, 995, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_77 :
    b4_10bbbbb_odBoxOk 1
      ⟨995, 1027, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_78 :
    b4_10bbbbb_odBoxOk 1
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_79 :
    b4_10bbbbb_odBoxOk 1
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_80 :
    b4_10bbbbb_odBoxOk 1
      ⟨1091, 1123, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_81 :
    b4_10bbbbb_odBoxOk 1
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_82 :
    b4_10bbbbb_odBoxOk 1
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_83 :
    b4_10bbbbb_odBoxOk 1
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_84 :
    b4_10bbbbb_odBoxOk 1
      ⟨1219, 1251, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_85 :
    b4_10bbbbb_odBoxOk 1
      ⟨1251, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_86 :
    b4_10bbbbb_odBoxOk 1
      ⟨1283, 1347, 64, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_87 :
    b4_10bbbbb_odBoxOk 1
      ⟨1347, 1411, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_88 :
    b4_10bbbbb_odBoxOk 1
      ⟨1411, 1475, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_89 :
    b4_10bbbbb_odBoxOk 1
      ⟨1475, 1539, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_90 :
    b4_10bbbbb_odBoxOk 1
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_91 :
    b4_10bbbbb_odBoxOk 1
      ⟨1603, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_92 :
    b4_10bbbbb_odBoxOk 1
      ⟨1667, 1731, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_93 :
    b4_10bbbbb_odBoxOk 1
      ⟨1731, 1795, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_94 :
    b4_10bbbbb_odBoxOk 1
      ⟨1795, 1859, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_95 :
    b4_10bbbbb_odBoxOk 1
      ⟨1859, 1923, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_96 :
    b4_10bbbbb_odBoxOk 1
      ⟨1923, 2051, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_97 :
    b4_10bbbbb_odBoxOk 1
      ⟨2051, 2179, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_98 :
    b4_10bbbbb_odBoxOk 1
      ⟨2179, 2307, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_99 :
    b4_10bbbbb_odBoxOk 1
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_100 :
    b4_10bbbbb_odBoxOk 1
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_101 :
    b4_10bbbbb_odBoxOk 1
      ⟨2563, 2691, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_102 :
    b4_10bbbbb_odBoxOk 1
      ⟨2691, 2819, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_103 :
    b4_10bbbbb_odBoxOk 1
      ⟨5638, 5891, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_104 :
    b4_10bbbbb_odBoxOk 1
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 1
      48 1
      659 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 1
      48 1
      2 1 (b4_10bbbbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_59 <|
  hr
private theorem b4_10bbbbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 1
      48 1
      659 64 b4_10bbbbb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od1_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 1
      48 1
      2 1 b4_10bbbbb_od1_boxes = true :=
  b4_10bbbbb_od1_ok_s0 <|
  b4_10bbbbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
