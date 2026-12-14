/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 7 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od7_0 :
    b6sh_07bbbba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_1 :
    b6sh_07bbbba_odBoxOk 7
      ⟨129, 131, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_2 :
    b6sh_07bbbba_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_3 :
    b6sh_07bbbba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_4 :
    b6sh_07bbbba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_5 :
    b6sh_07bbbba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_6 :
    b6sh_07bbbba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_7 :
    b6sh_07bbbba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_8 :
    b6sh_07bbbba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_9 :
    b6sh_07bbbba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_10 :
    b6sh_07bbbba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_11 :
    b6sh_07bbbba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_12 :
    b6sh_07bbbba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_13 :
    b6sh_07bbbba_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_14 :
    b6sh_07bbbba_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_15 :
    b6sh_07bbbba_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_16 :
    b6sh_07bbbba_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_17 :
    b6sh_07bbbba_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_18 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_19 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_20 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1130, 1131, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_21 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2262, 2263, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_22 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2263, 2264, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_23 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2264, 2265, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_24 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2265, 2266, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_25 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1133, 1134, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_26 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1134, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_27 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_28 :
    b6sh_07bbbba_odBoxOk 7
      ⟨568, 569, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_29 :
    b6sh_07bbbba_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_30 :
    b6sh_07bbbba_odBoxOk 7
      ⟨570, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_31 :
    b6sh_07bbbba_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_32 :
    b6sh_07bbbba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_33 :
    b6sh_07bbbba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_34 :
    b6sh_07bbbba_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_35 :
    b6sh_07bbbba_odBoxOk 7
      ⟨579, 583, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_36 :
    b6sh_07bbbba_odBoxOk 7
      ⟨583, 587, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_37 :
    b6sh_07bbbba_odBoxOk 7
      ⟨587, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_38 :
    b6sh_07bbbba_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_39 :
    b6sh_07bbbba_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_40 :
    b6sh_07bbbba_odBoxOk 7
      ⟨599, 607, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_41 :
    b6sh_07bbbba_odBoxOk 7
      ⟨607, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_42 :
    b6sh_07bbbba_odBoxOk 7
      ⟨615, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_43 :
    b6sh_07bbbba_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_44 :
    b6sh_07bbbba_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_45 :
    b6sh_07bbbba_odBoxOk 7
      ⟨639, 647, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_46 :
    b6sh_07bbbba_odBoxOk 7
      ⟨647, 655, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_47 :
    b6sh_07bbbba_odBoxOk 7
      ⟨655, 663, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_48 :
    b6sh_07bbbba_odBoxOk 7
      ⟨663, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_49 :
    b6sh_07bbbba_odBoxOk 7
      ⟨679, 695, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_50 :
    b6sh_07bbbba_odBoxOk 7
      ⟨695, 711, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_51 :
    b6sh_07bbbba_odBoxOk 7
      ⟨711, 727, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_52 :
    b6sh_07bbbba_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_53 :
    b6sh_07bbbba_odBoxOk 7
      ⟨743, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_54 :
    b6sh_07bbbba_odBoxOk 7
      ⟨759, 775, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_55 :
    b6sh_07bbbba_odBoxOk 7
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_56 :
    b6sh_07bbbba_odBoxOk 7
      ⟨791, 807, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_57 :
    b6sh_07bbbba_odBoxOk 7
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_58 :
    b6sh_07bbbba_odBoxOk 7
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_59 :
    b6sh_07bbbba_odBoxOk 7
      ⟨839, 871, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_60 :
    b6sh_07bbbba_odBoxOk 7
      ⟨871, 903, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_61 :
    b6sh_07bbbba_odBoxOk 7
      ⟨903, 935, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_62 :
    b6sh_07bbbba_odBoxOk 7
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_63 :
    b6sh_07bbbba_odBoxOk 7
      ⟨967, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_64 :
    b6sh_07bbbba_odBoxOk 7
      ⟨999, 1031, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_65 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_66 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_67 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_68 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_69 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_70 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_71 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_72 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1255, 1287, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_73 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1287, 1319, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_74 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1319, 1351, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_75 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1351, 1415, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_76 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1415, 1479, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_77 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1479, 1543, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_78 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1543, 1607, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_79 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_80 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_81 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1735, 1799, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_82 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1799, 1863, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_83 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1863, 1927, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_84 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1927, 1991, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_85 :
    b6sh_07bbbba_odBoxOk 7
      ⟨1991, 2055, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_86 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2055, 2119, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_87 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2119, 2183, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_88 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2183, 2247, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_89 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2247, 2375, 64, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_90 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2375, 2503, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_91 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2503, 2631, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_92 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2631, 2759, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_93 :
    b6sh_07bbbba_odBoxOk 7
      ⟨2759, 2887, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_94 :
    b6sh_07bbbba_odBoxOk 7
      ⟨5774, 5959, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_95 :
    b6sh_07bbbba_odBoxOk 7
      ⟨5959, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 7
      48 1
      871 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 7
      48 1
      8 1 (b6sh_07bbbba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_59 <|
  hr
private theorem b6sh_07bbbba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 7
      48 1
      871 64 b6sh_07bbbba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od7_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 7
      48 1
      8 1 b6sh_07bbbba_od7_boxes = true :=
  b6sh_07bbbba_od7_ok_s0 <|
  b6sh_07bbbba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
