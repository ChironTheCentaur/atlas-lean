/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B17bbCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.517]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8b_17bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_17bb_od7_0 :
    m8b_17bb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_1 :
    m8b_17bb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_2 :
    m8b_17bb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_3 :
    m8b_17bb_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_4 :
    m8b_17bb_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_5 :
    m8b_17bb_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_6 :
    m8b_17bb_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_7 :
    m8b_17bb_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_8 :
    m8b_17bb_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_9 :
    m8b_17bb_odBoxOk 7
      ⟨269, 270, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_10 :
    m8b_17bb_odBoxOk 7
      ⟨270, 271, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_11 :
    m8b_17bb_odBoxOk 7
      ⟨542, 543, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_12 :
    m8b_17bb_odBoxOk 7
      ⟨543, 544, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_13 :
    m8b_17bb_odBoxOk 7
      ⟨544, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_14 :
    m8b_17bb_odBoxOk 7
      ⟨545, 546, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_15 :
    m8b_17bb_odBoxOk 7
      ⟨546, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_16 :
    m8b_17bb_odBoxOk 7
      ⟨547, 548, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_17 :
    m8b_17bb_odBoxOk 7
      ⟨548, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_18 :
    m8b_17bb_odBoxOk 7
      ⟨549, 551, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_19 :
    m8b_17bb_odBoxOk 7
      ⟨551, 553, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_20 :
    m8b_17bb_odBoxOk 7
      ⟨553, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_21 :
    m8b_17bb_odBoxOk 7
      ⟨555, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_22 :
    m8b_17bb_odBoxOk 7
      ⟨557, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_23 :
    m8b_17bb_odBoxOk 7
      ⟨559, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_24 :
    m8b_17bb_odBoxOk 7
      ⟨561, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_25 :
    m8b_17bb_odBoxOk 7
      ⟨563, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_26 :
    m8b_17bb_odBoxOk 7
      ⟨565, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_27 :
    m8b_17bb_odBoxOk 7
      ⟨569, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_28 :
    m8b_17bb_odBoxOk 7
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_29 :
    m8b_17bb_odBoxOk 7
      ⟨577, 581, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_30 :
    m8b_17bb_odBoxOk 7
      ⟨581, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_31 :
    m8b_17bb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_32 :
    m8b_17bb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_33 :
    m8b_17bb_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_34 :
    m8b_17bb_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_35 :
    m8b_17bb_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_36 :
    m8b_17bb_odBoxOk 7
      ⟨605, 613, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_37 :
    m8b_17bb_odBoxOk 7
      ⟨613, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_38 :
    m8b_17bb_odBoxOk 7
      ⟨621, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_39 :
    m8b_17bb_odBoxOk 7
      ⟨629, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_40 :
    m8b_17bb_odBoxOk 7
      ⟨637, 645, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_41 :
    m8b_17bb_odBoxOk 7
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_42 :
    m8b_17bb_odBoxOk 7
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_43 :
    m8b_17bb_odBoxOk 7
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_44 :
    m8b_17bb_odBoxOk 7
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_45 :
    m8b_17bb_odBoxOk 7
      ⟨677, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_46 :
    m8b_17bb_odBoxOk 7
      ⟨685, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_47 :
    m8b_17bb_odBoxOk 7
      ⟨693, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_48 :
    m8b_17bb_odBoxOk 7
      ⟨701, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_49 :
    m8b_17bb_odBoxOk 7
      ⟨709, 717, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_50 :
    m8b_17bb_odBoxOk 7
      ⟨717, 725, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_51 :
    m8b_17bb_odBoxOk 7
      ⟨725, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_52 :
    m8b_17bb_odBoxOk 7
      ⟨741, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_53 :
    m8b_17bb_odBoxOk 7
      ⟨757, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_54 :
    m8b_17bb_odBoxOk 7
      ⟨773, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_55 :
    m8b_17bb_odBoxOk 7
      ⟨789, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_56 :
    m8b_17bb_odBoxOk 7
      ⟨805, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_57 :
    m8b_17bb_odBoxOk 7
      ⟨821, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_58 :
    m8b_17bb_odBoxOk 7
      ⟨837, 853, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_59 :
    m8b_17bb_odBoxOk 7
      ⟨853, 869, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_60 :
    m8b_17bb_odBoxOk 7
      ⟨869, 885, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_61 :
    m8b_17bb_odBoxOk 7
      ⟨885, 901, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_62 :
    m8b_17bb_odBoxOk 7
      ⟨901, 917, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_63 :
    m8b_17bb_odBoxOk 7
      ⟨917, 933, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_64 :
    m8b_17bb_odBoxOk 7
      ⟨933, 965, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_65 :
    m8b_17bb_odBoxOk 7
      ⟨965, 997, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_66 :
    m8b_17bb_odBoxOk 7
      ⟨997, 1029, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_67 :
    m8b_17bb_odBoxOk 7
      ⟨1029, 1061, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_68 :
    m8b_17bb_odBoxOk 7
      ⟨1061, 1093, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_69 :
    m8b_17bb_odBoxOk 7
      ⟨1093, 1125, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_70 :
    m8b_17bb_odBoxOk 7
      ⟨1125, 1157, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_71 :
    m8b_17bb_odBoxOk 7
      ⟨1157, 1189, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_72 :
    m8b_17bb_odBoxOk 7
      ⟨1189, 1221, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_73 :
    m8b_17bb_odBoxOk 7
      ⟨1221, 1253, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_74 :
    m8b_17bb_odBoxOk 7
      ⟨1253, 1317, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_75 :
    m8b_17bb_odBoxOk 7
      ⟨1317, 1381, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_76 :
    m8b_17bb_odBoxOk 7
      ⟨1381, 1445, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_77 :
    m8b_17bb_odBoxOk 7
      ⟨1445, 1509, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_78 :
    m8b_17bb_odBoxOk 7
      ⟨1509, 1573, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_79 :
    m8b_17bb_odBoxOk 7
      ⟨1573, 1637, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_80 :
    m8b_17bb_odBoxOk 7
      ⟨1637, 1701, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_81 :
    m8b_17bb_odBoxOk 7
      ⟨1701, 1765, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_82 :
    m8b_17bb_odBoxOk 7
      ⟨1765, 1829, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_83 :
    m8b_17bb_odBoxOk 7
      ⟨1829, 1893, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_84 :
    m8b_17bb_odBoxOk 7
      ⟨1893, 2021, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_85 :
    m8b_17bb_odBoxOk 7
      ⟨2021, 2149, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_86 :
    m8b_17bb_odBoxOk 7
      ⟨2149, 2277, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_87 :
    m8b_17bb_odBoxOk 7
      ⟨2277, 2405, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_88 :
    m8b_17bb_odBoxOk 7
      ⟨2405, 2533, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_89 :
    m8b_17bb_odBoxOk 7
      ⟨2533, 2661, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_90 :
    m8b_17bb_odBoxOk 7
      ⟨2661, 2789, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_91 :
    m8b_17bb_odBoxOk 7
      ⟨2789, 2917, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_92 :
    m8b_17bb_odBoxOk 7
      ⟨2917, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_17bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_17bb_pPos m8b_17bb_pNeg m8b_17bb_pPosCol m8b_17bb_pNegCol
      2064 2068 5155 5160 4000 7
      48 1
      869 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_17bb_pPos m8b_17bb_pNeg m8b_17bb_pPosCol m8b_17bb_pNegCol
      2064 2068 5155 5160 4000 7
      48 1
      8 1 (m8b_17bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_59 <|
  hr
private theorem m8b_17bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_17bb_pPos m8b_17bb_pNeg m8b_17bb_pPosCol m8b_17bb_pNegCol
      2064 2068 5155 5160 4000 7
      48 1
      869 64 m8b_17bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_17bb_od7_92 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_17bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_17bb_pPos m8b_17bb_pNeg m8b_17bb_pPosCol m8b_17bb_pNegCol
      2064 2068 5155 5160 4000 7
      48 1
      8 1 m8b_17bb_od7_boxes = true :=
  m8b_17bb_od7_ok_s0 <|
  m8b_17bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
