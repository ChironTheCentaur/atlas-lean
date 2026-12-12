/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_od7_0 :
    m9sc_08b_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_1 :
    m9sc_08b_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_2 :
    m9sc_08b_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_3 :
    m9sc_08b_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_4 :
    m9sc_08b_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_5 :
    m9sc_08b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_6 :
    m9sc_08b_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_7 :
    m9sc_08b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_8 :
    m9sc_08b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_9 :
    m9sc_08b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_10 :
    m9sc_08b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_11 :
    m9sc_08b_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_12 :
    m9sc_08b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_13 :
    m9sc_08b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_14 :
    m9sc_08b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_15 :
    m9sc_08b_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_16 :
    m9sc_08b_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_17 :
    m9sc_08b_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_18 :
    m9sc_08b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_19 :
    m9sc_08b_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_20 :
    m9sc_08b_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_21 :
    m9sc_08b_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_22 :
    m9sc_08b_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_23 :
    m9sc_08b_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_24 :
    m9sc_08b_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_25 :
    m9sc_08b_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_26 :
    m9sc_08b_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_27 :
    m9sc_08b_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_28 :
    m9sc_08b_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_29 :
    m9sc_08b_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_30 :
    m9sc_08b_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_31 :
    m9sc_08b_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_32 :
    m9sc_08b_odBoxOk 7
      ⟨581, 585, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_33 :
    m9sc_08b_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_34 :
    m9sc_08b_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_35 :
    m9sc_08b_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_36 :
    m9sc_08b_odBoxOk 7
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_37 :
    m9sc_08b_odBoxOk 7
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_38 :
    m9sc_08b_odBoxOk 7
      ⟨605, 613, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_39 :
    m9sc_08b_odBoxOk 7
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_40 :
    m9sc_08b_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_41 :
    m9sc_08b_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_42 :
    m9sc_08b_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_43 :
    m9sc_08b_odBoxOk 7
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_44 :
    m9sc_08b_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_45 :
    m9sc_08b_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_46 :
    m9sc_08b_odBoxOk 7
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_47 :
    m9sc_08b_odBoxOk 7
      ⟨677, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_48 :
    m9sc_08b_odBoxOk 7
      ⟨693, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_49 :
    m9sc_08b_odBoxOk 7
      ⟨709, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_50 :
    m9sc_08b_odBoxOk 7
      ⟨725, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_51 :
    m9sc_08b_odBoxOk 7
      ⟨741, 757, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_52 :
    m9sc_08b_odBoxOk 7
      ⟨757, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_53 :
    m9sc_08b_odBoxOk 7
      ⟨773, 789, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_54 :
    m9sc_08b_odBoxOk 7
      ⟨789, 805, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_55 :
    m9sc_08b_odBoxOk 7
      ⟨805, 821, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_56 :
    m9sc_08b_odBoxOk 7
      ⟨821, 837, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_57 :
    m9sc_08b_odBoxOk 7
      ⟨837, 853, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_58 :
    m9sc_08b_odBoxOk 7
      ⟨853, 869, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_59 :
    m9sc_08b_odBoxOk 7
      ⟨869, 885, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_60 :
    m9sc_08b_odBoxOk 7
      ⟨885, 901, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_61 :
    m9sc_08b_odBoxOk 7
      ⟨901, 917, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_62 :
    m9sc_08b_odBoxOk 7
      ⟨917, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_63 :
    m9sc_08b_odBoxOk 7
      ⟨933, 965, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_64 :
    m9sc_08b_odBoxOk 7
      ⟨965, 997, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_65 :
    m9sc_08b_odBoxOk 7
      ⟨997, 1029, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_66 :
    m9sc_08b_odBoxOk 7
      ⟨1029, 1061, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_67 :
    m9sc_08b_odBoxOk 7
      ⟨1061, 1093, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_68 :
    m9sc_08b_odBoxOk 7
      ⟨1093, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_69 :
    m9sc_08b_odBoxOk 7
      ⟨1125, 1157, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_70 :
    m9sc_08b_odBoxOk 7
      ⟨1157, 1189, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_71 :
    m9sc_08b_odBoxOk 7
      ⟨1189, 1221, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_72 :
    m9sc_08b_odBoxOk 7
      ⟨1221, 1253, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_73 :
    m9sc_08b_odBoxOk 7
      ⟨1253, 1285, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_74 :
    m9sc_08b_odBoxOk 7
      ⟨1285, 1317, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_75 :
    m9sc_08b_odBoxOk 7
      ⟨1317, 1349, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_76 :
    m9sc_08b_odBoxOk 7
      ⟨1349, 1381, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_77 :
    m9sc_08b_odBoxOk 7
      ⟨1381, 1413, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_78 :
    m9sc_08b_odBoxOk 7
      ⟨1413, 1445, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_79 :
    m9sc_08b_odBoxOk 7
      ⟨1445, 1477, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_80 :
    m9sc_08b_odBoxOk 7
      ⟨1477, 1509, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_81 :
    m9sc_08b_odBoxOk 7
      ⟨1509, 1573, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_82 :
    m9sc_08b_odBoxOk 7
      ⟨1573, 1637, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_83 :
    m9sc_08b_odBoxOk 7
      ⟨1637, 1701, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_84 :
    m9sc_08b_odBoxOk 7
      ⟨1701, 1765, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_85 :
    m9sc_08b_odBoxOk 7
      ⟨1765, 1829, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_86 :
    m9sc_08b_odBoxOk 7
      ⟨1829, 1893, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_87 :
    m9sc_08b_odBoxOk 7
      ⟨1893, 1957, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_88 :
    m9sc_08b_odBoxOk 7
      ⟨1957, 2021, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_89 :
    m9sc_08b_odBoxOk 7
      ⟨2021, 2085, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_90 :
    m9sc_08b_odBoxOk 7
      ⟨2085, 2149, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_91 :
    m9sc_08b_odBoxOk 7
      ⟨2149, 2213, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_92 :
    m9sc_08b_odBoxOk 7
      ⟨2213, 2277, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_93 :
    m9sc_08b_odBoxOk 7
      ⟨2277, 2341, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_94 :
    m9sc_08b_odBoxOk 7
      ⟨2341, 2469, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_95 :
    m9sc_08b_odBoxOk 7
      ⟨2469, 2597, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_96 :
    m9sc_08b_odBoxOk 7
      ⟨2597, 2725, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_97 :
    m9sc_08b_odBoxOk 7
      ⟨2725, 2853, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_98 :
    m9sc_08b_odBoxOk 7
      ⟨5706, 5925, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_99 :
    m9sc_08b_odBoxOk 7
      ⟨5925, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 7
      48 1
      885 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 7
      48 1
      8 1 (m9sc_08b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_59 <|
  hr
private theorem m9sc_08b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 7
      48 1
      885 64 m9sc_08b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od7_99 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_08b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 7
      48 1
      8 1 m9sc_08b_od7_boxes = true :=
  m9sc_08b_od7_ok_s0 <|
  m9sc_08b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
