/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05bbCore

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.517]x[1.381094,1.381875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9abb_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05bb_od8_0 :
    m9abb_05bb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_1 :
    m9abb_05bb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_2 :
    m9abb_05bb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_3 :
    m9abb_05bb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_4 :
    m9abb_05bb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_5 :
    m9abb_05bb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_6 :
    m9abb_05bb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_7 :
    m9abb_05bb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_8 :
    m9abb_05bb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_9 :
    m9abb_05bb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_10 :
    m9abb_05bb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_11 :
    m9abb_05bb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_12 :
    m9abb_05bb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_13 :
    m9abb_05bb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_14 :
    m9abb_05bb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_15 :
    m9abb_05bb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_16 :
    m9abb_05bb_odBoxOk 8
      ⟨323, 324, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_17 :
    m9abb_05bb_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_18 :
    m9abb_05bb_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_19 :
    m9abb_05bb_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_20 :
    m9abb_05bb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_21 :
    m9abb_05bb_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_22 :
    m9abb_05bb_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_23 :
    m9abb_05bb_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_24 :
    m9abb_05bb_odBoxOk 8
      ⟨655, 657, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_25 :
    m9abb_05bb_odBoxOk 8
      ⟨657, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_26 :
    m9abb_05bb_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_27 :
    m9abb_05bb_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_28 :
    m9abb_05bb_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_29 :
    m9abb_05bb_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_30 :
    m9abb_05bb_odBoxOk 8
      ⟨667, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_31 :
    m9abb_05bb_odBoxOk 8
      ⟨669, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_32 :
    m9abb_05bb_odBoxOk 8
      ⟨673, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_33 :
    m9abb_05bb_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_34 :
    m9abb_05bb_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_35 :
    m9abb_05bb_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_36 :
    m9abb_05bb_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_37 :
    m9abb_05bb_odBoxOk 8
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_38 :
    m9abb_05bb_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_39 :
    m9abb_05bb_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_40 :
    m9abb_05bb_odBoxOk 8
      ⟨705, 713, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_41 :
    m9abb_05bb_odBoxOk 8
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_42 :
    m9abb_05bb_odBoxOk 8
      ⟨721, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_43 :
    m9abb_05bb_odBoxOk 8
      ⟨729, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_44 :
    m9abb_05bb_odBoxOk 8
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_45 :
    m9abb_05bb_odBoxOk 8
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_46 :
    m9abb_05bb_odBoxOk 8
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_47 :
    m9abb_05bb_odBoxOk 8
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_48 :
    m9abb_05bb_odBoxOk 8
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_49 :
    m9abb_05bb_odBoxOk 8
      ⟨777, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_50 :
    m9abb_05bb_odBoxOk 8
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_51 :
    m9abb_05bb_odBoxOk 8
      ⟨793, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_52 :
    m9abb_05bb_odBoxOk 8
      ⟨801, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_53 :
    m9abb_05bb_odBoxOk 8
      ⟨809, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_54 :
    m9abb_05bb_odBoxOk 8
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_55 :
    m9abb_05bb_odBoxOk 8
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_56 :
    m9abb_05bb_odBoxOk 8
      ⟨833, 849, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_57 :
    m9abb_05bb_odBoxOk 8
      ⟨849, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_58 :
    m9abb_05bb_odBoxOk 8
      ⟨865, 881, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_59 :
    m9abb_05bb_odBoxOk 8
      ⟨881, 897, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_60 :
    m9abb_05bb_odBoxOk 8
      ⟨897, 913, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_61 :
    m9abb_05bb_odBoxOk 8
      ⟨913, 929, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_62 :
    m9abb_05bb_odBoxOk 8
      ⟨929, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_63 :
    m9abb_05bb_odBoxOk 8
      ⟨945, 961, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_64 :
    m9abb_05bb_odBoxOk 8
      ⟨961, 977, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_65 :
    m9abb_05bb_odBoxOk 8
      ⟨977, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_66 :
    m9abb_05bb_odBoxOk 8
      ⟨993, 1009, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_67 :
    m9abb_05bb_odBoxOk 8
      ⟨1009, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_68 :
    m9abb_05bb_odBoxOk 8
      ⟨1025, 1041, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_69 :
    m9abb_05bb_odBoxOk 8
      ⟨1041, 1057, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_70 :
    m9abb_05bb_odBoxOk 8
      ⟨1057, 1089, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_71 :
    m9abb_05bb_odBoxOk 8
      ⟨1089, 1121, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_72 :
    m9abb_05bb_odBoxOk 8
      ⟨1121, 1153, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_73 :
    m9abb_05bb_odBoxOk 8
      ⟨1153, 1185, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_74 :
    m9abb_05bb_odBoxOk 8
      ⟨1185, 1217, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_75 :
    m9abb_05bb_odBoxOk 8
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_76 :
    m9abb_05bb_odBoxOk 8
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_77 :
    m9abb_05bb_odBoxOk 8
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_78 :
    m9abb_05bb_odBoxOk 8
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_79 :
    m9abb_05bb_odBoxOk 8
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_80 :
    m9abb_05bb_odBoxOk 8
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_81 :
    m9abb_05bb_odBoxOk 8
      ⟨1409, 1441, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_82 :
    m9abb_05bb_odBoxOk 8
      ⟨1441, 1505, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_83 :
    m9abb_05bb_odBoxOk 8
      ⟨1505, 1569, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_84 :
    m9abb_05bb_odBoxOk 8
      ⟨1569, 1633, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_85 :
    m9abb_05bb_odBoxOk 8
      ⟨1633, 1697, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_86 :
    m9abb_05bb_odBoxOk 8
      ⟨1697, 1761, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_87 :
    m9abb_05bb_odBoxOk 8
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_88 :
    m9abb_05bb_odBoxOk 8
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_89 :
    m9abb_05bb_odBoxOk 8
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_90 :
    m9abb_05bb_odBoxOk 8
      ⟨1953, 2017, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_91 :
    m9abb_05bb_odBoxOk 8
      ⟨2017, 2081, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_92 :
    m9abb_05bb_odBoxOk 8
      ⟨2081, 2145, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_93 :
    m9abb_05bb_odBoxOk 8
      ⟨2145, 2209, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_94 :
    m9abb_05bb_odBoxOk 8
      ⟨2209, 2273, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_95 :
    m9abb_05bb_odBoxOk 8
      ⟨2273, 2401, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_96 :
    m9abb_05bb_odBoxOk 8
      ⟨2401, 2529, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_97 :
    m9abb_05bb_odBoxOk 8
      ⟨2529, 2657, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_98 :
    m9abb_05bb_odBoxOk 8
      ⟨2657, 2785, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_99 :
    m9abb_05bb_odBoxOk 8
      ⟨2785, 2913, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_100 :
    m9abb_05bb_odBoxOk 8
      ⟨2913, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 8
      48 1
      897 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 8
      48 1
      9 1 (m9abb_05bb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_59 <|
  hr
private theorem m9abb_05bb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 8
      48 1
      897 64 m9abb_05bb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od8_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05bb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 8
      48 1
      9 1 m9abb_05bb_od8_boxes = true :=
  m9abb_05bb_od8_ok_s0 <|
  m9abb_05bb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
