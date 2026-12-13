/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07bbCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.391094,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5bh_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07bb_od7_0 :
    b5bh_07bb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_1 :
    b5bh_07bb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_2 :
    b5bh_07bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_3 :
    b5bh_07bb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_4 :
    b5bh_07bb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_5 :
    b5bh_07bb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_6 :
    b5bh_07bb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_7 :
    b5bh_07bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_8 :
    b5bh_07bb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_9 :
    b5bh_07bb_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_10 :
    b5bh_07bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_11 :
    b5bh_07bb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_12 :
    b5bh_07bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_13 :
    b5bh_07bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_14 :
    b5bh_07bb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_15 :
    b5bh_07bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_16 :
    b5bh_07bb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_17 :
    b5bh_07bb_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_18 :
    b5bh_07bb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_19 :
    b5bh_07bb_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_20 :
    b5bh_07bb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_21 :
    b5bh_07bb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_22 :
    b5bh_07bb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_23 :
    b5bh_07bb_odBoxOk 7
      ⟨1135, 1137, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_24 :
    b5bh_07bb_odBoxOk 7
      ⟨1137, 1139, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_25 :
    b5bh_07bb_odBoxOk 7
      ⟨1139, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_26 :
    b5bh_07bb_odBoxOk 7
      ⟨1141, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_27 :
    b5bh_07bb_odBoxOk 7
      ⟨1143, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_28 :
    b5bh_07bb_odBoxOk 7
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_29 :
    b5bh_07bb_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_30 :
    b5bh_07bb_odBoxOk 7
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_31 :
    b5bh_07bb_odBoxOk 7
      ⟨1159, 1167, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_32 :
    b5bh_07bb_odBoxOk 7
      ⟨1167, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_33 :
    b5bh_07bb_odBoxOk 7
      ⟨1175, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_34 :
    b5bh_07bb_odBoxOk 7
      ⟨1183, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_35 :
    b5bh_07bb_odBoxOk 7
      ⟨1191, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_36 :
    b5bh_07bb_odBoxOk 7
      ⟨1199, 1215, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_37 :
    b5bh_07bb_odBoxOk 7
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_38 :
    b5bh_07bb_odBoxOk 7
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_39 :
    b5bh_07bb_odBoxOk 7
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_40 :
    b5bh_07bb_odBoxOk 7
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_41 :
    b5bh_07bb_odBoxOk 7
      ⟨1279, 1295, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_42 :
    b5bh_07bb_odBoxOk 7
      ⟨1295, 1311, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_43 :
    b5bh_07bb_odBoxOk 7
      ⟨1311, 1343, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_44 :
    b5bh_07bb_odBoxOk 7
      ⟨1343, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_45 :
    b5bh_07bb_odBoxOk 7
      ⟨1375, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_46 :
    b5bh_07bb_odBoxOk 7
      ⟨1407, 1439, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_47 :
    b5bh_07bb_odBoxOk 7
      ⟨1439, 1471, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_48 :
    b5bh_07bb_odBoxOk 7
      ⟨1471, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_49 :
    b5bh_07bb_odBoxOk 7
      ⟨1503, 1535, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_50 :
    b5bh_07bb_odBoxOk 7
      ⟨1535, 1567, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_51 :
    b5bh_07bb_odBoxOk 7
      ⟨1567, 1599, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_52 :
    b5bh_07bb_odBoxOk 7
      ⟨1599, 1631, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_53 :
    b5bh_07bb_odBoxOk 7
      ⟨1631, 1695, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_54 :
    b5bh_07bb_odBoxOk 7
      ⟨1695, 1759, 128, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_55 :
    b5bh_07bb_odBoxOk 7
      ⟨1759, 1823, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_56 :
    b5bh_07bb_odBoxOk 7
      ⟨1823, 1887, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_57 :
    b5bh_07bb_odBoxOk 7
      ⟨1887, 1951, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_58 :
    b5bh_07bb_odBoxOk 7
      ⟨1951, 2015, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_59 :
    b5bh_07bb_odBoxOk 7
      ⟨2015, 2079, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_60 :
    b5bh_07bb_odBoxOk 7
      ⟨2079, 2143, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_61 :
    b5bh_07bb_odBoxOk 7
      ⟨2143, 2207, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_62 :
    b5bh_07bb_odBoxOk 7
      ⟨2207, 2271, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_63 :
    b5bh_07bb_odBoxOk 7
      ⟨2271, 2335, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_64 :
    b5bh_07bb_odBoxOk 7
      ⟨2335, 2399, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_65 :
    b5bh_07bb_odBoxOk 7
      ⟨2399, 2463, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_66 :
    b5bh_07bb_odBoxOk 7
      ⟨2463, 2527, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_67 :
    b5bh_07bb_odBoxOk 7
      ⟨2527, 2655, 128, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_68 :
    b5bh_07bb_odBoxOk 7
      ⟨2655, 2783, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_69 :
    b5bh_07bb_odBoxOk 7
      ⟨2783, 2911, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_70 :
    b5bh_07bb_odBoxOk 7
      ⟨2911, 3039, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_71 :
    b5bh_07bb_odBoxOk 7
      ⟨3039, 3167, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_72 :
    b5bh_07bb_odBoxOk 7
      ⟨3167, 3295, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_73 :
    b5bh_07bb_odBoxOk 7
      ⟨3295, 3423, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_74 :
    b5bh_07bb_odBoxOk 7
      ⟨3423, 3551, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_75 :
    b5bh_07bb_odBoxOk 7
      ⟨3551, 3679, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_76 :
    b5bh_07bb_odBoxOk 7
      ⟨3679, 3807, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_77 :
    b5bh_07bb_odBoxOk 7
      ⟨3807, 3935, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_78 :
    b5bh_07bb_odBoxOk 7
      ⟨3935, 4191, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_79 :
    b5bh_07bb_odBoxOk 7
      ⟨4191, 4447, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_80 :
    b5bh_07bb_odBoxOk 7
      ⟨4447, 4703, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_81 :
    b5bh_07bb_odBoxOk 7
      ⟨4703, 4959, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_82 :
    b5bh_07bb_odBoxOk 7
      ⟨4959, 5215, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_83 :
    b5bh_07bb_odBoxOk 7
      ⟨5215, 5471, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_84 :
    b5bh_07bb_odBoxOk 7
      ⟨5471, 5727, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_85 :
    b5bh_07bb_odBoxOk 7
      ⟨5727, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 7
      48 1
      2079 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 7
      48 1
      8 1 (b5bh_07bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_59 <|
  hr
private theorem b5bh_07bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 7
      48 1
      2079 128 b5bh_07bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 7
      48 1
      8 1 b5bh_07bb_od7_boxes = true :=
  b5bh_07bb_od7_ok_s0 <|
  b5bh_07bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
