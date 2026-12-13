/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od7_0 :
    m9sbb_00bb_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_1 :
    m9sbb_00bb_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_2 :
    m9sbb_00bb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_3 :
    m9sbb_00bb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_4 :
    m9sbb_00bb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_5 :
    m9sbb_00bb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_6 :
    m9sbb_00bb_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_7 :
    m9sbb_00bb_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_8 :
    m9sbb_00bb_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_9 :
    m9sbb_00bb_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_10 :
    m9sbb_00bb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_11 :
    m9sbb_00bb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_12 :
    m9sbb_00bb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_13 :
    m9sbb_00bb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_14 :
    m9sbb_00bb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_15 :
    m9sbb_00bb_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_16 :
    m9sbb_00bb_odBoxOk 7
      ⟨559, 560, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_17 :
    m9sbb_00bb_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_18 :
    m9sbb_00bb_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_19 :
    m9sbb_00bb_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_20 :
    m9sbb_00bb_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_21 :
    m9sbb_00bb_odBoxOk 7
      ⟨564, 565, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_22 :
    m9sbb_00bb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_23 :
    m9sbb_00bb_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_24 :
    m9sbb_00bb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_25 :
    m9sbb_00bb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_26 :
    m9sbb_00bb_odBoxOk 7
      ⟨567, 568, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_27 :
    m9sbb_00bb_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_28 :
    m9sbb_00bb_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_29 :
    m9sbb_00bb_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_30 :
    m9sbb_00bb_odBoxOk 7
      ⟨571, 572, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_31 :
    m9sbb_00bb_odBoxOk 7
      ⟨286, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_32 :
    m9sbb_00bb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_33 :
    m9sbb_00bb_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_34 :
    m9sbb_00bb_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_35 :
    m9sbb_00bb_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_36 :
    m9sbb_00bb_odBoxOk 7
      ⟨291, 293, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_37 :
    m9sbb_00bb_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_38 :
    m9sbb_00bb_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_39 :
    m9sbb_00bb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_40 :
    m9sbb_00bb_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_41 :
    m9sbb_00bb_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_42 :
    m9sbb_00bb_odBoxOk 7
      ⟨303, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_43 :
    m9sbb_00bb_odBoxOk 7
      ⟨305, 309, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_44 :
    m9sbb_00bb_odBoxOk 7
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_45 :
    m9sbb_00bb_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_46 :
    m9sbb_00bb_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_47 :
    m9sbb_00bb_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_48 :
    m9sbb_00bb_odBoxOk 7
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_49 :
    m9sbb_00bb_odBoxOk 7
      ⟨329, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_50 :
    m9sbb_00bb_odBoxOk 7
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_51 :
    m9sbb_00bb_odBoxOk 7
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_52 :
    m9sbb_00bb_odBoxOk 7
      ⟨341, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_53 :
    m9sbb_00bb_odBoxOk 7
      ⟨349, 357, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_54 :
    m9sbb_00bb_odBoxOk 7
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_55 :
    m9sbb_00bb_odBoxOk 7
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_56 :
    m9sbb_00bb_odBoxOk 7
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_57 :
    m9sbb_00bb_odBoxOk 7
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_58 :
    m9sbb_00bb_odBoxOk 7
      ⟨389, 397, 32, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_59 :
    m9sbb_00bb_odBoxOk 7
      ⟨397, 405, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_60 :
    m9sbb_00bb_odBoxOk 7
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_61 :
    m9sbb_00bb_odBoxOk 7
      ⟨413, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_62 :
    m9sbb_00bb_odBoxOk 7
      ⟨421, 429, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_63 :
    m9sbb_00bb_odBoxOk 7
      ⟨429, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_64 :
    m9sbb_00bb_odBoxOk 7
      ⟨437, 445, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_65 :
    m9sbb_00bb_odBoxOk 7
      ⟨445, 453, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_66 :
    m9sbb_00bb_odBoxOk 7
      ⟨453, 469, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_67 :
    m9sbb_00bb_odBoxOk 7
      ⟨469, 485, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_68 :
    m9sbb_00bb_odBoxOk 7
      ⟨485, 501, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_69 :
    m9sbb_00bb_odBoxOk 7
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_70 :
    m9sbb_00bb_odBoxOk 7
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_71 :
    m9sbb_00bb_odBoxOk 7
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_72 :
    m9sbb_00bb_odBoxOk 7
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_73 :
    m9sbb_00bb_odBoxOk 7
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_74 :
    m9sbb_00bb_odBoxOk 7
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_75 :
    m9sbb_00bb_odBoxOk 7
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_76 :
    m9sbb_00bb_odBoxOk 7
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_77 :
    m9sbb_00bb_odBoxOk 7
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_78 :
    m9sbb_00bb_odBoxOk 7
      ⟨645, 661, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_79 :
    m9sbb_00bb_odBoxOk 7
      ⟨661, 677, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_80 :
    m9sbb_00bb_odBoxOk 7
      ⟨677, 709, 32, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_81 :
    m9sbb_00bb_odBoxOk 7
      ⟨709, 741, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_82 :
    m9sbb_00bb_odBoxOk 7
      ⟨741, 773, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_83 :
    m9sbb_00bb_odBoxOk 7
      ⟨773, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_84 :
    m9sbb_00bb_odBoxOk 7
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_85 :
    m9sbb_00bb_odBoxOk 7
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_86 :
    m9sbb_00bb_odBoxOk 7
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_87 :
    m9sbb_00bb_odBoxOk 7
      ⟨901, 933, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_88 :
    m9sbb_00bb_odBoxOk 7
      ⟨933, 965, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_89 :
    m9sbb_00bb_odBoxOk 7
      ⟨965, 997, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_90 :
    m9sbb_00bb_odBoxOk 7
      ⟨997, 1029, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_91 :
    m9sbb_00bb_odBoxOk 7
      ⟨1029, 1093, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_92 :
    m9sbb_00bb_odBoxOk 7
      ⟨1093, 1157, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_93 :
    m9sbb_00bb_odBoxOk 7
      ⟨1157, 1221, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_94 :
    m9sbb_00bb_odBoxOk 7
      ⟨1221, 1285, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_95 :
    m9sbb_00bb_odBoxOk 7
      ⟨1285, 1349, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_96 :
    m9sbb_00bb_odBoxOk 7
      ⟨1349, 1413, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_97 :
    m9sbb_00bb_odBoxOk 7
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_98 :
    m9sbb_00bb_odBoxOk 7
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 7
      48 1
      405 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 7
      48 1
      8 1 (m9sbb_00bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_59 <|
  hr
private theorem m9sbb_00bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 7
      48 1
      405 32 m9sbb_00bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od7_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 7
      48 1
      8 1 m9sbb_00bb_od7_boxes = true :=
  m9sbb_00bb_od7_ok_s0 <|
  m9sbb_00bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
