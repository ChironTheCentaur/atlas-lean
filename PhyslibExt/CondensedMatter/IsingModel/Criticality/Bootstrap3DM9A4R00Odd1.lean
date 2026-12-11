/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od1_0 :
    m9a4r_00_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_1 :
    m9a4r_00_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_2 :
    m9a4r_00_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_3 :
    m9a4r_00_odBoxOk 1
      ⟨135, 143, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_4 :
    m9a4r_00_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_5 :
    m9a4r_00_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_6 :
    m9a4r_00_odBoxOk 1
      ⟨159, 167, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_7 :
    m9a4r_00_odBoxOk 1
      ⟨167, 175, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_8 :
    m9a4r_00_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_9 :
    m9a4r_00_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_10 :
    m9a4r_00_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_11 :
    m9a4r_00_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_12 :
    m9a4r_00_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_13 :
    m9a4r_00_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_14 :
    m9a4r_00_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_15 :
    m9a4r_00_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_16 :
    m9a4r_00_odBoxOk 1
      ⟨239, 247, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_17 :
    m9a4r_00_odBoxOk 1
      ⟨247, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_18 :
    m9a4r_00_odBoxOk 1
      ⟨255, 263, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_19 :
    m9a4r_00_odBoxOk 1
      ⟨263, 271, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_20 :
    m9a4r_00_odBoxOk 1
      ⟨271, 275, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_21 :
    m9a4r_00_odBoxOk 1
      ⟨275, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_22 :
    m9a4r_00_odBoxOk 1
      ⟨279, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_23 :
    m9a4r_00_odBoxOk 1
      ⟨283, 287, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_24 :
    m9a4r_00_odBoxOk 1
      ⟨287, 291, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_25 :
    m9a4r_00_odBoxOk 1
      ⟨291, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_26 :
    m9a4r_00_odBoxOk 1
      ⟨295, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_27 :
    m9a4r_00_odBoxOk 1
      ⟨299, 301, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_28 :
    m9a4r_00_odBoxOk 1
      ⟨301, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_29 :
    m9a4r_00_odBoxOk 1
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_30 :
    m9a4r_00_odBoxOk 1
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_31 :
    m9a4r_00_odBoxOk 1
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_32 :
    m9a4r_00_odBoxOk 1
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_33 :
    m9a4r_00_odBoxOk 1
      ⟨311, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_34 :
    m9a4r_00_odBoxOk 1
      ⟨313, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_35 :
    m9a4r_00_odBoxOk 1
      ⟨315, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_36 :
    m9a4r_00_odBoxOk 1
      ⟨319, 323, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_37 :
    m9a4r_00_odBoxOk 1
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_38 :
    m9a4r_00_odBoxOk 1
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_39 :
    m9a4r_00_odBoxOk 1
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_40 :
    m9a4r_00_odBoxOk 1
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_41 :
    m9a4r_00_odBoxOk 1
      ⟨339, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_42 :
    m9a4r_00_odBoxOk 1
      ⟨347, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_43 :
    m9a4r_00_odBoxOk 1
      ⟨355, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_44 :
    m9a4r_00_odBoxOk 1
      ⟨363, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_45 :
    m9a4r_00_odBoxOk 1
      ⟨371, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_46 :
    m9a4r_00_odBoxOk 1
      ⟨379, 387, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_47 :
    m9a4r_00_odBoxOk 1
      ⟨387, 395, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_48 :
    m9a4r_00_odBoxOk 1
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_49 :
    m9a4r_00_odBoxOk 1
      ⟨403, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_50 :
    m9a4r_00_odBoxOk 1
      ⟨419, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_51 :
    m9a4r_00_odBoxOk 1
      ⟨435, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_52 :
    m9a4r_00_odBoxOk 1
      ⟨451, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_53 :
    m9a4r_00_odBoxOk 1
      ⟨467, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_54 :
    m9a4r_00_odBoxOk 1
      ⟨483, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_55 :
    m9a4r_00_odBoxOk 1
      ⟨499, 515, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_56 :
    m9a4r_00_odBoxOk 1
      ⟨515, 531, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_57 :
    m9a4r_00_odBoxOk 1
      ⟨531, 547, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_58 :
    m9a4r_00_odBoxOk 1
      ⟨547, 563, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_59 :
    m9a4r_00_odBoxOk 1
      ⟨563, 579, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_60 :
    m9a4r_00_odBoxOk 1
      ⟨579, 595, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_61 :
    m9a4r_00_odBoxOk 1
      ⟨595, 611, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_62 :
    m9a4r_00_odBoxOk 1
      ⟨611, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_63 :
    m9a4r_00_odBoxOk 1
      ⟨627, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_64 :
    m9a4r_00_odBoxOk 1
      ⟨643, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_65 :
    m9a4r_00_odBoxOk 1
      ⟨659, 675, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_66 :
    m9a4r_00_odBoxOk 1
      ⟨675, 691, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_67 :
    m9a4r_00_odBoxOk 1
      ⟨691, 707, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_68 :
    m9a4r_00_odBoxOk 1
      ⟨707, 723, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_69 :
    m9a4r_00_odBoxOk 1
      ⟨723, 739, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_70 :
    m9a4r_00_odBoxOk 1
      ⟨739, 755, 64, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_71 :
    m9a4r_00_odBoxOk 1
      ⟨755, 771, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_72 :
    m9a4r_00_odBoxOk 1
      ⟨771, 787, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_73 :
    m9a4r_00_odBoxOk 1
      ⟨787, 819, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_74 :
    m9a4r_00_odBoxOk 1
      ⟨819, 851, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_75 :
    m9a4r_00_odBoxOk 1
      ⟨851, 883, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_76 :
    m9a4r_00_odBoxOk 1
      ⟨883, 915, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_77 :
    m9a4r_00_odBoxOk 1
      ⟨915, 947, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_78 :
    m9a4r_00_odBoxOk 1
      ⟨947, 979, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_79 :
    m9a4r_00_odBoxOk 1
      ⟨979, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_80 :
    m9a4r_00_odBoxOk 1
      ⟨1011, 1043, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_81 :
    m9a4r_00_odBoxOk 1
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_82 :
    m9a4r_00_odBoxOk 1
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_83 :
    m9a4r_00_odBoxOk 1
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_84 :
    m9a4r_00_odBoxOk 1
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_85 :
    m9a4r_00_odBoxOk 1
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_86 :
    m9a4r_00_odBoxOk 1
      ⟨1203, 1267, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_87 :
    m9a4r_00_odBoxOk 1
      ⟨1267, 1331, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_88 :
    m9a4r_00_odBoxOk 1
      ⟨1331, 1395, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_89 :
    m9a4r_00_odBoxOk 1
      ⟨1395, 1459, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_90 :
    m9a4r_00_odBoxOk 1
      ⟨1459, 1523, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_91 :
    m9a4r_00_odBoxOk 1
      ⟨1523, 1587, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_92 :
    m9a4r_00_odBoxOk 1
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_93 :
    m9a4r_00_odBoxOk 1
      ⟨1651, 1715, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_94 :
    m9a4r_00_odBoxOk 1
      ⟨1715, 1779, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_95 :
    m9a4r_00_odBoxOk 1
      ⟨1779, 1907, 64, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_96 :
    m9a4r_00_odBoxOk 1
      ⟨1907, 2035, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_97 :
    m9a4r_00_odBoxOk 1
      ⟨2035, 2163, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_98 :
    m9a4r_00_odBoxOk 1
      ⟨2163, 2291, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_99 :
    m9a4r_00_odBoxOk 1
      ⟨2291, 2419, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_100 :
    m9a4r_00_odBoxOk 1
      ⟨2419, 2547, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_101 :
    m9a4r_00_odBoxOk 1
      ⟨2547, 2675, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_102 :
    m9a4r_00_odBoxOk 1
      ⟨2675, 2803, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_103 :
    m9a4r_00_odBoxOk 1
      ⟨2803, 2931, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_104 :
    m9a4r_00_odBoxOk 1
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 1
      48 1
      579 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 1
      48 1
      2 1 (m9a4r_00_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_59 <|
  hr
private theorem m9a4r_00_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 1
      48 1
      579 64 m9a4r_00_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od1_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 1
      48 1
      2 1 m9a4r_00_od1_boxes = true :=
  m9a4r_00_od1_ok_s0 <|
  m9a4r_00_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
