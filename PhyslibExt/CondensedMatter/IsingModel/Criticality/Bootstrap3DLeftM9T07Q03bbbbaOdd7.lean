/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_od7_0 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_1 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨129, 131, 16, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_2 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨131, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_3 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_4 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_5 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_6 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_7 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_8 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_9 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_10 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_11 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_12 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_13 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_14 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_15 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1122, 1123, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_16 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1123, 1124, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_17 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1124, 1125, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_18 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1125, 1126, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_19 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1126, 1127, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_20 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1127, 1128, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_21 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_22 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1129, 1131, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_23 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1131, 1133, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_24 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1133, 1135, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_25 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1135, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_26 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1139, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_27 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_28 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1147, 1155, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_29 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1155, 1163, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_30 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_31 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1171, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_32 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1179, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_33 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1187, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_34 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1203, 1219, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_35 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_36 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_37 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_38 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1267, 1283, 128, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_39 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1283, 1299, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_40 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1299, 1331, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_41 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1331, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_42 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1363, 1395, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_43 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1395, 1427, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_44 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1427, 1459, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_45 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1459, 1491, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_46 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1491, 1523, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_47 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1523, 1555, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_48 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1555, 1587, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_49 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1587, 1619, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_50 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1619, 1651, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_51 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1651, 1683, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_52 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1683, 1747, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_53 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1747, 1811, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_54 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1811, 1875, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_55 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1875, 1939, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_56 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨1939, 2003, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_57 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2003, 2067, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_58 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2067, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_59 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2131, 2195, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_60 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2195, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_61 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2259, 2323, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_62 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2323, 2387, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_63 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2387, 2451, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_64 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2451, 2515, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_65 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2515, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_66 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2579, 2643, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_67 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2643, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_68 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2707, 2771, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_69 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2771, 2899, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_70 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨2899, 3027, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_71 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3027, 3155, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_72 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3155, 3283, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_73 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3283, 3411, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_74 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3411, 3539, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_75 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3539, 3667, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_76 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3667, 3795, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_77 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3795, 3923, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_78 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨3923, 4051, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_79 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4051, 4179, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_80 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4179, 4307, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_81 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4307, 4435, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_82 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4435, 4563, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_83 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4563, 4691, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_84 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4691, 4947, 128, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_85 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨4947, 5203, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_86 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨5203, 5459, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_87 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨5459, 5715, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_88 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨11430, 11859, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_89 :
    m9t07q_03bbbba_odBoxOk 7
      ⟨11859, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 7
      48 1
      2195 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 7
      48 1
      8 1 (m9t07q_03bbbba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_59 <|
  hr
private theorem m9t07q_03bbbba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 7
      48 1
      2195 128 m9t07q_03bbbba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od7_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bbbba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 7
      48 1
      8 1 m9t07q_03bbbba_od7_boxes = true :=
  m9t07q_03bbbba_od7_ok_s0 <|
  m9t07q_03bbbba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
