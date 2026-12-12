/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbbCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07s_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bbb_od7_0 :
    m9t07s_03bbb_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_1 :
    m9t07s_03bbb_odBoxOk 7
      ⟨129, 131, 16, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_2 :
    m9t07s_03bbb_odBoxOk 7
      ⟨131, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_3 :
    m9t07s_03bbb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_4 :
    m9t07s_03bbb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_5 :
    m9t07s_03bbb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_6 :
    m9t07s_03bbb_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_7 :
    m9t07s_03bbb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_8 :
    m9t07s_03bbb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_9 :
    m9t07s_03bbb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_10 :
    m9t07s_03bbb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_11 :
    m9t07s_03bbb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_12 :
    m9t07s_03bbb_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_13 :
    m9t07s_03bbb_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_14 :
    m9t07s_03bbb_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_15 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1124, 1125, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_16 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1125, 1126, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_17 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1126, 1127, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_18 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2254, 2255, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_19 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2255, 2256, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_20 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2256, 2257, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_21 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2257, 2258, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_22 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1129, 1130, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_23 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_24 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1131, 1133, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_25 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1133, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_26 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1135, 1137, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_27 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1137, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_28 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1141, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_29 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_30 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1149, 1157, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_31 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1157, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_32 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1165, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_33 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1173, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_34 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1181, 1189, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_35 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1189, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_36 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_37 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_38 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_39 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_40 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1269, 1285, 128, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_41 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1285, 1317, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_42 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1317, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_43 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1349, 1381, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_44 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1381, 1413, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_45 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1413, 1445, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_46 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1445, 1477, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_47 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1477, 1509, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_48 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1509, 1541, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_49 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1541, 1573, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_50 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1573, 1605, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_51 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1605, 1669, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_52 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1669, 1733, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_53 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1733, 1797, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_54 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1797, 1861, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_55 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1861, 1925, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_56 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1925, 1989, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_57 :
    m9t07s_03bbb_odBoxOk 7
      ⟨1989, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_58 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2053, 2117, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_59 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2117, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_60 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_61 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_62 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_63 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_64 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2437, 2565, 128, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_65 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2565, 2693, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_66 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2693, 2821, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_67 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2821, 2949, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_68 :
    m9t07s_03bbb_odBoxOk 7
      ⟨2949, 3077, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_69 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3077, 3205, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_70 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3205, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_71 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3333, 3461, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_72 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_73 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_74 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3717, 3845, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_75 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3845, 3973, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_76 :
    m9t07s_03bbb_odBoxOk 7
      ⟨3973, 4101, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_77 :
    m9t07s_03bbb_odBoxOk 7
      ⟨4101, 4357, 128, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_78 :
    m9t07s_03bbb_odBoxOk 7
      ⟨4357, 4613, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_79 :
    m9t07s_03bbb_odBoxOk 7
      ⟨4613, 4869, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_80 :
    m9t07s_03bbb_odBoxOk 7
      ⟨4869, 5125, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_81 :
    m9t07s_03bbb_odBoxOk 7
      ⟨5125, 5381, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_82 :
    m9t07s_03bbb_odBoxOk 7
      ⟨5381, 5637, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_83 :
    m9t07s_03bbb_odBoxOk 7
      ⟨11274, 11781, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_84 :
    m9t07s_03bbb_odBoxOk 7
      ⟨11781, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 7
      48 1
      2181 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 7
      48 1
      8 1 (m9t07s_03bbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_59 <|
  hr
private theorem m9t07s_03bbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 7
      48 1
      2181 128 m9t07s_03bbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od7_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 7
      48 1
      8 1 m9t07s_03bbb_od7_boxes = true :=
  m9t07s_03bbb_od7_ok_s0 <|
  m9t07s_03bbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
