/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505bbbCore

/-!
# Mixed Even Chunk 5 for `[0.51675,0.517]x[1.39275,1.393]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t05_05bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05bbb_ev10_0 :
    m9t05_05bbb_evBoxOk 10 ⟨704, 705, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_1 :
    m9t05_05bbb_evBoxOk 10 ⟨705, 707, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_2 :
    m9t05_05bbb_evBoxOk 10 ⟨707, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_3 :
    m9t05_05bbb_evBoxOk 10 ⟨709, 711, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_4 :
    m9t05_05bbb_evBoxOk 10 ⟨711, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_5 :
    m9t05_05bbb_evBoxOk 10 ⟨713, 715, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_6 :
    m9t05_05bbb_evBoxOk 10 ⟨715, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_7 :
    m9t05_05bbb_evBoxOk 10 ⟨719, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_8 :
    m9t05_05bbb_evBoxOk 10 ⟨723, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_9 :
    m9t05_05bbb_evBoxOk 10 ⟨727, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_10 :
    m9t05_05bbb_evBoxOk 10 ⟨731, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_11 :
    m9t05_05bbb_evBoxOk 10 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_12 :
    m9t05_05bbb_evBoxOk 10 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_13 :
    m9t05_05bbb_evBoxOk 10 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_14 :
    m9t05_05bbb_evBoxOk 10 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_15 :
    m9t05_05bbb_evBoxOk 10 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_16 :
    m9t05_05bbb_evBoxOk 10 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_17 :
    m9t05_05bbb_evBoxOk 10 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_18 :
    m9t05_05bbb_evBoxOk 10 ⟨763, 771, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_19 :
    m9t05_05bbb_evBoxOk 10 ⟨771, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_20 :
    m9t05_05bbb_evBoxOk 10 ⟨779, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_21 :
    m9t05_05bbb_evBoxOk 10 ⟨787, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_22 :
    m9t05_05bbb_evBoxOk 10 ⟨795, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_23 :
    m9t05_05bbb_evBoxOk 10 ⟨803, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_24 :
    m9t05_05bbb_evBoxOk 10 ⟨811, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_25 :
    m9t05_05bbb_evBoxOk 10 ⟨819, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_26 :
    m9t05_05bbb_evBoxOk 10 ⟨827, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_27 :
    m9t05_05bbb_evBoxOk 10 ⟨835, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_28 :
    m9t05_05bbb_evBoxOk 10 ⟨843, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_29 :
    m9t05_05bbb_evBoxOk 10 ⟨851, 859, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_30 :
    m9t05_05bbb_evBoxOk 10 ⟨859, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_31 :
    m9t05_05bbb_evBoxOk 10 ⟨867, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_32 :
    m9t05_05bbb_evBoxOk 10 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_33 :
    m9t05_05bbb_evBoxOk 10 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_34 :
    m9t05_05bbb_evBoxOk 10 ⟨891, 899, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_35 :
    m9t05_05bbb_evBoxOk 10 ⟨899, 907, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_36 :
    m9t05_05bbb_evBoxOk 10 ⟨907, 915, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_37 :
    m9t05_05bbb_evBoxOk 10 ⟨915, 923, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_38 :
    m9t05_05bbb_evBoxOk 10 ⟨923, 931, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_39 :
    m9t05_05bbb_evBoxOk 10 ⟨931, 939, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_40 :
    m9t05_05bbb_evBoxOk 10 ⟨939, 947, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_41 :
    m9t05_05bbb_evBoxOk 10 ⟨947, 955, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_42 :
    m9t05_05bbb_evBoxOk 10 ⟨955, 963, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_43 :
    m9t05_05bbb_evBoxOk 10 ⟨963, 971, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_44 :
    m9t05_05bbb_evBoxOk 10 ⟨971, 979, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_45 :
    m9t05_05bbb_evBoxOk 10 ⟨979, 987, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_46 :
    m9t05_05bbb_evBoxOk 10 ⟨987, 995, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_47 :
    m9t05_05bbb_evBoxOk 10 ⟨995, 1003, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_48 :
    m9t05_05bbb_evBoxOk 10 ⟨1003, 1019, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_49 :
    m9t05_05bbb_evBoxOk 10 ⟨1019, 1035, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_50 :
    m9t05_05bbb_evBoxOk 10 ⟨1035, 1051, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_51 :
    m9t05_05bbb_evBoxOk 10 ⟨1051, 1067, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_52 :
    m9t05_05bbb_evBoxOk 10 ⟨1067, 1083, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_53 :
    m9t05_05bbb_evBoxOk 10 ⟨1083, 1099, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_54 :
    m9t05_05bbb_evBoxOk 10 ⟨1099, 1115, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_55 :
    m9t05_05bbb_evBoxOk 10 ⟨1115, 1131, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_56 :
    m9t05_05bbb_evBoxOk 10 ⟨1131, 1147, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_57 :
    m9t05_05bbb_evBoxOk 10 ⟨1147, 1163, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_58 :
    m9t05_05bbb_evBoxOk 10 ⟨1163, 1179, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_59 :
    m9t05_05bbb_evBoxOk 10 ⟨1179, 1195, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_60 :
    m9t05_05bbb_evBoxOk 10 ⟨1195, 1211, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_61 :
    m9t05_05bbb_evBoxOk 10 ⟨1211, 1227, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_62 :
    m9t05_05bbb_evBoxOk 10 ⟨1227, 1243, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_63 :
    m9t05_05bbb_evBoxOk 10 ⟨1243, 1259, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_64 :
    m9t05_05bbb_evBoxOk 10 ⟨1259, 1275, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_65 :
    m9t05_05bbb_evBoxOk 10 ⟨1275, 1291, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_66 :
    m9t05_05bbb_evBoxOk 10 ⟨1291, 1323, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_67 :
    m9t05_05bbb_evBoxOk 10 ⟨1323, 1355, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_68 :
    m9t05_05bbb_evBoxOk 10 ⟨1355, 1387, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_69 :
    m9t05_05bbb_evBoxOk 10 ⟨1387, 1419, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_70 :
    m9t05_05bbb_evBoxOk 10 ⟨1419, 1451, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_71 :
    m9t05_05bbb_evBoxOk 10 ⟨1451, 1483, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_72 :
    m9t05_05bbb_evBoxOk 10 ⟨1483, 1515, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_73 :
    m9t05_05bbb_evBoxOk 10 ⟨1515, 1547, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_74 :
    m9t05_05bbb_evBoxOk 10 ⟨1547, 1579, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_75 :
    m9t05_05bbb_evBoxOk 10 ⟨1579, 1611, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_76 :
    m9t05_05bbb_evBoxOk 10 ⟨1611, 1643, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_77 :
    m9t05_05bbb_evBoxOk 10 ⟨1643, 1675, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_78 :
    m9t05_05bbb_evBoxOk 10 ⟨1675, 1707, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_79 :
    m9t05_05bbb_evBoxOk 10 ⟨1707, 1739, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_80 :
    m9t05_05bbb_evBoxOk 10 ⟨1739, 1771, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_81 :
    m9t05_05bbb_evBoxOk 10 ⟨1771, 1803, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_82 :
    m9t05_05bbb_evBoxOk 10 ⟨1803, 1867, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_83 :
    m9t05_05bbb_evBoxOk 10 ⟨1867, 1931, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_84 :
    m9t05_05bbb_evBoxOk 10 ⟨1931, 1995, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_85 :
    m9t05_05bbb_evBoxOk 10 ⟨1995, 2059, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_86 :
    m9t05_05bbb_evBoxOk 10 ⟨2059, 2123, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_87 :
    m9t05_05bbb_evBoxOk 10 ⟨2123, 2187, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_88 :
    m9t05_05bbb_evBoxOk 10 ⟨2187, 2251, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_89 :
    m9t05_05bbb_evBoxOk 10 ⟨2251, 2315, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_90 :
    m9t05_05bbb_evBoxOk 10 ⟨2315, 2379, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_91 :
    m9t05_05bbb_evBoxOk 10 ⟨2379, 2443, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_92 :
    m9t05_05bbb_evBoxOk 10 ⟨2443, 2507, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_93 :
    m9t05_05bbb_evBoxOk 10 ⟨2507, 2571, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_94 :
    m9t05_05bbb_evBoxOk 10 ⟨2571, 2635, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_95 :
    m9t05_05bbb_evBoxOk 10 ⟨2635, 2699, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_96 :
    m9t05_05bbb_evBoxOk 10 ⟨2699, 2763, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_97 :
    m9t05_05bbb_evBoxOk 10 ⟨2763, 2827, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_98 :
    m9t05_05bbb_evBoxOk 10 ⟨2827, 2891, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_99 :
    m9t05_05bbb_evBoxOk 10 ⟨2891, 2955, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_100 :
    m9t05_05bbb_evBoxOk 10 ⟨2955, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05bbb_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_m11 m9t05_05bbb_m12 m9t05_05bbb_m22
      m9t05_05bbb_m11Col m9t05_05bbb_m12Col m9t05_05bbb_m22Col
      m9t05_05bbb_hsI m9t05_05bbb_hσI m9t05_05bbb_heI
      10 48 1
      1195 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_m11 m9t05_05bbb_m12 m9t05_05bbb_m22
      m9t05_05bbb_m11Col m9t05_05bbb_m12Col m9t05_05bbb_m22Col
      m9t05_05bbb_hsI m9t05_05bbb_hσI m9t05_05bbb_heI
      10 48 1
      11 1 (m9t05_05bbb_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_59 <|
  hr
private theorem m9t05_05bbb_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_m11 m9t05_05bbb_m12 m9t05_05bbb_m22
      m9t05_05bbb_m11Col m9t05_05bbb_m12Col m9t05_05bbb_m22Col
      m9t05_05bbb_hsI m9t05_05bbb_hσI m9t05_05bbb_heI
      10 48 1
      1195 64 m9t05_05bbb_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05bbb_ev10_100 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_05bbb_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05bbb_m11 m9t05_05bbb_m12 m9t05_05bbb_m22
      m9t05_05bbb_m11Col m9t05_05bbb_m12Col m9t05_05bbb_m22Col
      m9t05_05bbb_hsI m9t05_05bbb_hσI m9t05_05bbb_heI
      10 48 1
      11 1 m9t05_05bbb_ev10_boxes = true :=
  m9t05_05bbb_ev10_ok_s0 <|
  m9t05_05bbb_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
