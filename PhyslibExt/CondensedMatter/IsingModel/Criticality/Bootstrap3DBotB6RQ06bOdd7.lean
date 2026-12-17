/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06bCore

/-!
# Mixed Odd Chunk 7 for `[0.517525,0.5177]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6rq_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06b_od7_0 :
    b6rq_06b_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_1 :
    b6rq_06b_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_2 :
    b6rq_06b_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_3 :
    b6rq_06b_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_4 :
    b6rq_06b_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_5 :
    b6rq_06b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_6 :
    b6rq_06b_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_7 :
    b6rq_06b_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_8 :
    b6rq_06b_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_9 :
    b6rq_06b_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_10 :
    b6rq_06b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_11 :
    b6rq_06b_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_12 :
    b6rq_06b_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_13 :
    b6rq_06b_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_14 :
    b6rq_06b_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_15 :
    b6rq_06b_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_16 :
    b6rq_06b_odBoxOk 7
      ⟨565, 566, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_17 :
    b6rq_06b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_18 :
    b6rq_06b_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_19 :
    b6rq_06b_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_20 :
    b6rq_06b_odBoxOk 7
      ⟨1135, 1137, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_21 :
    b6rq_06b_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_22 :
    b6rq_06b_odBoxOk 7
      ⟨1139, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_23 :
    b6rq_06b_odBoxOk 7
      ⟨1141, 1145, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_24 :
    b6rq_06b_odBoxOk 7
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_25 :
    b6rq_06b_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_26 :
    b6rq_06b_odBoxOk 7
      ⟨1153, 1157, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_27 :
    b6rq_06b_odBoxOk 7
      ⟨1157, 1165, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_28 :
    b6rq_06b_odBoxOk 7
      ⟨1165, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_29 :
    b6rq_06b_odBoxOk 7
      ⟨1173, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_30 :
    b6rq_06b_odBoxOk 7
      ⟨1181, 1189, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_31 :
    b6rq_06b_odBoxOk 7
      ⟨1189, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_32 :
    b6rq_06b_odBoxOk 7
      ⟨1197, 1213, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_33 :
    b6rq_06b_odBoxOk 7
      ⟨1213, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_34 :
    b6rq_06b_odBoxOk 7
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_35 :
    b6rq_06b_odBoxOk 7
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_36 :
    b6rq_06b_odBoxOk 7
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_37 :
    b6rq_06b_odBoxOk 7
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_38 :
    b6rq_06b_odBoxOk 7
      ⟨1293, 1309, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_39 :
    b6rq_06b_odBoxOk 7
      ⟨1309, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_40 :
    b6rq_06b_odBoxOk 7
      ⟨1341, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_41 :
    b6rq_06b_odBoxOk 7
      ⟨1373, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_42 :
    b6rq_06b_odBoxOk 7
      ⟨1405, 1437, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_43 :
    b6rq_06b_odBoxOk 7
      ⟨1437, 1469, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_44 :
    b6rq_06b_odBoxOk 7
      ⟨1469, 1501, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_45 :
    b6rq_06b_odBoxOk 7
      ⟨1501, 1533, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_46 :
    b6rq_06b_odBoxOk 7
      ⟨1533, 1565, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_47 :
    b6rq_06b_odBoxOk 7
      ⟨1565, 1597, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_48 :
    b6rq_06b_odBoxOk 7
      ⟨1597, 1629, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_49 :
    b6rq_06b_odBoxOk 7
      ⟨1629, 1693, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_50 :
    b6rq_06b_odBoxOk 7
      ⟨1693, 1757, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_51 :
    b6rq_06b_odBoxOk 7
      ⟨1757, 1821, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_52 :
    b6rq_06b_odBoxOk 7
      ⟨1821, 1885, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_53 :
    b6rq_06b_odBoxOk 7
      ⟨1885, 1949, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_54 :
    b6rq_06b_odBoxOk 7
      ⟨1949, 2013, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_55 :
    b6rq_06b_odBoxOk 7
      ⟨2013, 2077, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_56 :
    b6rq_06b_odBoxOk 7
      ⟨2077, 2141, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_57 :
    b6rq_06b_odBoxOk 7
      ⟨2141, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_58 :
    b6rq_06b_odBoxOk 7
      ⟨2205, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_59 :
    b6rq_06b_odBoxOk 7
      ⟨2269, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_60 :
    b6rq_06b_odBoxOk 7
      ⟨2333, 2397, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_61 :
    b6rq_06b_odBoxOk 7
      ⟨2397, 2461, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_62 :
    b6rq_06b_odBoxOk 7
      ⟨2461, 2525, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_63 :
    b6rq_06b_odBoxOk 7
      ⟨2525, 2589, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_64 :
    b6rq_06b_odBoxOk 7
      ⟨2589, 2717, 128, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_65 :
    b6rq_06b_odBoxOk 7
      ⟨2717, 2845, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_66 :
    b6rq_06b_odBoxOk 7
      ⟨2845, 2973, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_67 :
    b6rq_06b_odBoxOk 7
      ⟨2973, 3101, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_68 :
    b6rq_06b_odBoxOk 7
      ⟨3101, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_69 :
    b6rq_06b_odBoxOk 7
      ⟨3229, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_70 :
    b6rq_06b_odBoxOk 7
      ⟨3357, 3485, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_71 :
    b6rq_06b_odBoxOk 7
      ⟨3485, 3613, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_72 :
    b6rq_06b_odBoxOk 7
      ⟨3613, 3741, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_73 :
    b6rq_06b_odBoxOk 7
      ⟨3741, 3869, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_74 :
    b6rq_06b_odBoxOk 7
      ⟨3869, 3997, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_75 :
    b6rq_06b_odBoxOk 7
      ⟨3997, 4125, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_76 :
    b6rq_06b_odBoxOk 7
      ⟨4125, 4253, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_77 :
    b6rq_06b_odBoxOk 7
      ⟨4253, 4381, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_78 :
    b6rq_06b_odBoxOk 7
      ⟨4381, 4509, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_79 :
    b6rq_06b_odBoxOk 7
      ⟨4509, 4637, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_80 :
    b6rq_06b_odBoxOk 7
      ⟨4637, 4893, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_81 :
    b6rq_06b_odBoxOk 7
      ⟨4893, 5149, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_82 :
    b6rq_06b_odBoxOk 7
      ⟨5149, 5405, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_83 :
    b6rq_06b_odBoxOk 7
      ⟨5405, 5661, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_84 :
    b6rq_06b_odBoxOk 7
      ⟨11322, 11805, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_85 :
    b6rq_06b_odBoxOk 7
      ⟨11805, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 7
      48 1
      2333 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 7
      48 1
      8 1 (b6rq_06b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_59 <|
  hr
private theorem b6rq_06b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 7
      48 1
      2333 128 b6rq_06b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 7
      48 1
      8 1 b6rq_06b_od7_boxes = true :=
  b6rq_06b_od7_ok_s0 <|
  b6rq_06b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
