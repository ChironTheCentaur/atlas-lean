/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC09bCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.3785,1.379]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9sc_09b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_09b_od7_0 :
    m9sc_09b_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_1 :
    m9sc_09b_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_2 :
    m9sc_09b_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_3 :
    m9sc_09b_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_4 :
    m9sc_09b_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_5 :
    m9sc_09b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_6 :
    m9sc_09b_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_7 :
    m9sc_09b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_8 :
    m9sc_09b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_9 :
    m9sc_09b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_10 :
    m9sc_09b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_11 :
    m9sc_09b_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_12 :
    m9sc_09b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_13 :
    m9sc_09b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_14 :
    m9sc_09b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_15 :
    m9sc_09b_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_16 :
    m9sc_09b_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_17 :
    m9sc_09b_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_18 :
    m9sc_09b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_19 :
    m9sc_09b_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_20 :
    m9sc_09b_odBoxOk 7
      ⟨564, 565, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_21 :
    m9sc_09b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_22 :
    m9sc_09b_odBoxOk 7
      ⟨1131, 1133, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_23 :
    m9sc_09b_odBoxOk 7
      ⟨1133, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_24 :
    m9sc_09b_odBoxOk 7
      ⟨1135, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_25 :
    m9sc_09b_odBoxOk 7
      ⟨1137, 1139, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_26 :
    m9sc_09b_odBoxOk 7
      ⟨1139, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_27 :
    m9sc_09b_odBoxOk 7
      ⟨1141, 1145, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_28 :
    m9sc_09b_odBoxOk 7
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_29 :
    m9sc_09b_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_30 :
    m9sc_09b_odBoxOk 7
      ⟨1153, 1157, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_31 :
    m9sc_09b_odBoxOk 7
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_32 :
    m9sc_09b_odBoxOk 7
      ⟨1161, 1169, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_33 :
    m9sc_09b_odBoxOk 7
      ⟨1169, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_34 :
    m9sc_09b_odBoxOk 7
      ⟨1177, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_35 :
    m9sc_09b_odBoxOk 7
      ⟨1185, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_36 :
    m9sc_09b_odBoxOk 7
      ⟨1193, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_37 :
    m9sc_09b_odBoxOk 7
      ⟨1201, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_38 :
    m9sc_09b_odBoxOk 7
      ⟨1209, 1225, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_39 :
    m9sc_09b_odBoxOk 7
      ⟨1225, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_40 :
    m9sc_09b_odBoxOk 7
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_41 :
    m9sc_09b_odBoxOk 7
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_42 :
    m9sc_09b_odBoxOk 7
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_43 :
    m9sc_09b_odBoxOk 7
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_44 :
    m9sc_09b_odBoxOk 7
      ⟨1305, 1321, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_45 :
    m9sc_09b_odBoxOk 7
      ⟨1321, 1337, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_46 :
    m9sc_09b_odBoxOk 7
      ⟨1337, 1353, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_47 :
    m9sc_09b_odBoxOk 7
      ⟨1353, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_48 :
    m9sc_09b_odBoxOk 7
      ⟨1385, 1417, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_49 :
    m9sc_09b_odBoxOk 7
      ⟨1417, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_50 :
    m9sc_09b_odBoxOk 7
      ⟨1449, 1481, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_51 :
    m9sc_09b_odBoxOk 7
      ⟨1481, 1513, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_52 :
    m9sc_09b_odBoxOk 7
      ⟨1513, 1545, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_53 :
    m9sc_09b_odBoxOk 7
      ⟨1545, 1577, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_54 :
    m9sc_09b_odBoxOk 7
      ⟨1577, 1609, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_55 :
    m9sc_09b_odBoxOk 7
      ⟨1609, 1641, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_56 :
    m9sc_09b_odBoxOk 7
      ⟨1641, 1673, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_57 :
    m9sc_09b_odBoxOk 7
      ⟨1673, 1705, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_58 :
    m9sc_09b_odBoxOk 7
      ⟨1705, 1737, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_59 :
    m9sc_09b_odBoxOk 7
      ⟨1737, 1769, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_60 :
    m9sc_09b_odBoxOk 7
      ⟨1769, 1801, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_61 :
    m9sc_09b_odBoxOk 7
      ⟨1801, 1833, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_62 :
    m9sc_09b_odBoxOk 7
      ⟨1833, 1865, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_63 :
    m9sc_09b_odBoxOk 7
      ⟨1865, 1929, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_64 :
    m9sc_09b_odBoxOk 7
      ⟨1929, 1993, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_65 :
    m9sc_09b_odBoxOk 7
      ⟨1993, 2057, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_66 :
    m9sc_09b_odBoxOk 7
      ⟨2057, 2121, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_67 :
    m9sc_09b_odBoxOk 7
      ⟨2121, 2185, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_68 :
    m9sc_09b_odBoxOk 7
      ⟨2185, 2249, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_69 :
    m9sc_09b_odBoxOk 7
      ⟨2249, 2313, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_70 :
    m9sc_09b_odBoxOk 7
      ⟨2313, 2377, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_71 :
    m9sc_09b_odBoxOk 7
      ⟨2377, 2441, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_72 :
    m9sc_09b_odBoxOk 7
      ⟨2441, 2505, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_73 :
    m9sc_09b_odBoxOk 7
      ⟨2505, 2569, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_74 :
    m9sc_09b_odBoxOk 7
      ⟨2569, 2633, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_75 :
    m9sc_09b_odBoxOk 7
      ⟨2633, 2697, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_76 :
    m9sc_09b_odBoxOk 7
      ⟨2697, 2761, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_77 :
    m9sc_09b_odBoxOk 7
      ⟨2761, 2825, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_78 :
    m9sc_09b_odBoxOk 7
      ⟨2825, 2889, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_79 :
    m9sc_09b_odBoxOk 7
      ⟨2889, 2953, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_80 :
    m9sc_09b_odBoxOk 7
      ⟨2953, 3017, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_81 :
    m9sc_09b_odBoxOk 7
      ⟨3017, 3145, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_82 :
    m9sc_09b_odBoxOk 7
      ⟨3145, 3273, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_83 :
    m9sc_09b_odBoxOk 7
      ⟨3273, 3401, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_84 :
    m9sc_09b_odBoxOk 7
      ⟨3401, 3529, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_85 :
    m9sc_09b_odBoxOk 7
      ⟨3529, 3657, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_86 :
    m9sc_09b_odBoxOk 7
      ⟨3657, 3785, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_87 :
    m9sc_09b_odBoxOk 7
      ⟨3785, 3913, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_88 :
    m9sc_09b_odBoxOk 7
      ⟨3913, 4041, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_89 :
    m9sc_09b_odBoxOk 7
      ⟨4041, 4169, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_90 :
    m9sc_09b_odBoxOk 7
      ⟨4169, 4297, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_91 :
    m9sc_09b_odBoxOk 7
      ⟨4297, 4425, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_92 :
    m9sc_09b_odBoxOk 7
      ⟨4425, 4553, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_93 :
    m9sc_09b_odBoxOk 7
      ⟨4553, 4681, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_94 :
    m9sc_09b_odBoxOk 7
      ⟨4681, 4937, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_95 :
    m9sc_09b_odBoxOk 7
      ⟨4937, 5193, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_96 :
    m9sc_09b_odBoxOk 7
      ⟨5193, 5449, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_97 :
    m9sc_09b_odBoxOk 7
      ⟨5449, 5705, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_98 :
    m9sc_09b_odBoxOk 7
      ⟨11410, 11849, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_99 :
    m9sc_09b_odBoxOk 7
      ⟨11849, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 7
      48 1
      1769 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 7
      48 1
      8 1 (m9sc_09b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_59 <|
  hr
private theorem m9sc_09b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 7
      48 1
      1769 128 m9sc_09b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od7_99 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_09b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 7
      48 1
      8 1 m9sc_09b_od7_boxes = true :=
  m9sc_09b_od7_ok_s0 <|
  m9sc_09b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
