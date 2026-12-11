/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06baCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.375625,1.376406]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aba_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06ba_od9_0 :
    m9aba_06ba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_1 :
    m9aba_06ba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_2 :
    m9aba_06ba_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_3 :
    m9aba_06ba_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_4 :
    m9aba_06ba_odBoxOk 9
      ⟨164, 165, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_5 :
    m9aba_06ba_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_6 :
    m9aba_06ba_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_7 :
    m9aba_06ba_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_8 :
    m9aba_06ba_odBoxOk 9
      ⟨333, 334, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_9 :
    m9aba_06ba_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_10 :
    m9aba_06ba_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_11 :
    m9aba_06ba_odBoxOk 9
      ⟨670, 671, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_12 :
    m9aba_06ba_odBoxOk 9
      ⟨671, 672, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_13 :
    m9aba_06ba_odBoxOk 9
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_14 :
    m9aba_06ba_odBoxOk 9
      ⟨673, 674, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_15 :
    m9aba_06ba_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_16 :
    m9aba_06ba_odBoxOk 9
      ⟨675, 677, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_17 :
    m9aba_06ba_odBoxOk 9
      ⟨677, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_18 :
    m9aba_06ba_odBoxOk 9
      ⟨679, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_19 :
    m9aba_06ba_odBoxOk 9
      ⟨681, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_20 :
    m9aba_06ba_odBoxOk 9
      ⟨683, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_21 :
    m9aba_06ba_odBoxOk 9
      ⟨685, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_22 :
    m9aba_06ba_odBoxOk 9
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_23 :
    m9aba_06ba_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_24 :
    m9aba_06ba_odBoxOk 9
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_25 :
    m9aba_06ba_odBoxOk 9
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_26 :
    m9aba_06ba_odBoxOk 9
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_27 :
    m9aba_06ba_odBoxOk 9
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_28 :
    m9aba_06ba_odBoxOk 9
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_29 :
    m9aba_06ba_odBoxOk 9
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_30 :
    m9aba_06ba_odBoxOk 9
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_31 :
    m9aba_06ba_odBoxOk 9
      ⟨745, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_32 :
    m9aba_06ba_odBoxOk 9
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_33 :
    m9aba_06ba_odBoxOk 9
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_34 :
    m9aba_06ba_odBoxOk 9
      ⟨769, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_35 :
    m9aba_06ba_odBoxOk 9
      ⟨785, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_36 :
    m9aba_06ba_odBoxOk 9
      ⟨801, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_37 :
    m9aba_06ba_odBoxOk 9
      ⟨817, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_38 :
    m9aba_06ba_odBoxOk 9
      ⟨833, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_39 :
    m9aba_06ba_odBoxOk 9
      ⟨849, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_40 :
    m9aba_06ba_odBoxOk 9
      ⟨865, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_41 :
    m9aba_06ba_odBoxOk 9
      ⟨881, 897, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_42 :
    m9aba_06ba_odBoxOk 9
      ⟨897, 913, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_43 :
    m9aba_06ba_odBoxOk 9
      ⟨913, 929, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_44 :
    m9aba_06ba_odBoxOk 9
      ⟨929, 945, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_45 :
    m9aba_06ba_odBoxOk 9
      ⟨945, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_46 :
    m9aba_06ba_odBoxOk 9
      ⟨961, 993, 64, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_47 :
    m9aba_06ba_odBoxOk 9
      ⟨993, 1025, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_48 :
    m9aba_06ba_odBoxOk 9
      ⟨1025, 1057, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_49 :
    m9aba_06ba_odBoxOk 9
      ⟨1057, 1089, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_50 :
    m9aba_06ba_odBoxOk 9
      ⟨1089, 1121, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_51 :
    m9aba_06ba_odBoxOk 9
      ⟨1121, 1153, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_52 :
    m9aba_06ba_odBoxOk 9
      ⟨1153, 1185, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_53 :
    m9aba_06ba_odBoxOk 9
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_54 :
    m9aba_06ba_odBoxOk 9
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_55 :
    m9aba_06ba_odBoxOk 9
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_56 :
    m9aba_06ba_odBoxOk 9
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_57 :
    m9aba_06ba_odBoxOk 9
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_58 :
    m9aba_06ba_odBoxOk 9
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_59 :
    m9aba_06ba_odBoxOk 9
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_60 :
    m9aba_06ba_odBoxOk 9
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_61 :
    m9aba_06ba_odBoxOk 9
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_62 :
    m9aba_06ba_odBoxOk 9
      ⟨1473, 1505, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_63 :
    m9aba_06ba_odBoxOk 9
      ⟨1505, 1569, 64, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_64 :
    m9aba_06ba_odBoxOk 9
      ⟨1569, 1633, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_65 :
    m9aba_06ba_odBoxOk 9
      ⟨1633, 1697, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_66 :
    m9aba_06ba_odBoxOk 9
      ⟨1697, 1761, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_67 :
    m9aba_06ba_odBoxOk 9
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_68 :
    m9aba_06ba_odBoxOk 9
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_69 :
    m9aba_06ba_odBoxOk 9
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_70 :
    m9aba_06ba_odBoxOk 9
      ⟨1953, 2017, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_71 :
    m9aba_06ba_odBoxOk 9
      ⟨2017, 2081, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_72 :
    m9aba_06ba_odBoxOk 9
      ⟨2081, 2145, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_73 :
    m9aba_06ba_odBoxOk 9
      ⟨2145, 2209, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_74 :
    m9aba_06ba_odBoxOk 9
      ⟨2209, 2273, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_75 :
    m9aba_06ba_odBoxOk 9
      ⟨2273, 2401, 64, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_76 :
    m9aba_06ba_odBoxOk 9
      ⟨2401, 2529, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_77 :
    m9aba_06ba_odBoxOk 9
      ⟨2529, 2657, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_78 :
    m9aba_06ba_odBoxOk 9
      ⟨2657, 2785, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_79 :
    m9aba_06ba_odBoxOk 9
      ⟨2785, 2913, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_80 :
    m9aba_06ba_odBoxOk 9
      ⟨2913, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 9
      48 1
      1409 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 9
      48 1
      10 1 (m9aba_06ba_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_59 <|
  hr
private theorem m9aba_06ba_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 9
      48 1
      1409 64 m9aba_06ba_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 9
      48 1
      10 1 m9aba_06ba_od9_boxes = true :=
  m9aba_06ba_od9_ok_s0 <|
  m9aba_06ba_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
