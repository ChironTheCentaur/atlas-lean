/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B03aCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.518225]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r2b_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_03a_od7_0 :
    b6r2b_03a_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_1 :
    b6r2b_03a_odBoxOk 7
      ⟨65, 66, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_2 :
    b6r2b_03a_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_3 :
    b6r2b_03a_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_4 :
    b6r2b_03a_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_5 :
    b6r2b_03a_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_6 :
    b6r2b_03a_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_7 :
    b6r2b_03a_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_8 :
    b6r2b_03a_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_9 :
    b6r2b_03a_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_10 :
    b6r2b_03a_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_11 :
    b6r2b_03a_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_12 :
    b6r2b_03a_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_13 :
    b6r2b_03a_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_14 :
    b6r2b_03a_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_15 :
    b6r2b_03a_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_16 :
    b6r2b_03a_odBoxOk 7
      ⟨564, 565, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_17 :
    b6r2b_03a_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_18 :
    b6r2b_03a_odBoxOk 7
      ⟨1131, 1133, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_19 :
    b6r2b_03a_odBoxOk 7
      ⟨1133, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_20 :
    b6r2b_03a_odBoxOk 7
      ⟨1135, 1137, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_21 :
    b6r2b_03a_odBoxOk 7
      ⟨1137, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_22 :
    b6r2b_03a_odBoxOk 7
      ⟨1139, 1143, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_23 :
    b6r2b_03a_odBoxOk 7
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_24 :
    b6r2b_03a_odBoxOk 7
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_25 :
    b6r2b_03a_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_26 :
    b6r2b_03a_odBoxOk 7
      ⟨1155, 1163, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_27 :
    b6r2b_03a_odBoxOk 7
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_28 :
    b6r2b_03a_odBoxOk 7
      ⟨1171, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_29 :
    b6r2b_03a_odBoxOk 7
      ⟨1179, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_30 :
    b6r2b_03a_odBoxOk 7
      ⟨1187, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_31 :
    b6r2b_03a_odBoxOk 7
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_32 :
    b6r2b_03a_odBoxOk 7
      ⟨1211, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_33 :
    b6r2b_03a_odBoxOk 7
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_34 :
    b6r2b_03a_odBoxOk 7
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_35 :
    b6r2b_03a_odBoxOk 7
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_36 :
    b6r2b_03a_odBoxOk 7
      ⟨1275, 1291, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_37 :
    b6r2b_03a_odBoxOk 7
      ⟨1291, 1307, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_38 :
    b6r2b_03a_odBoxOk 7
      ⟨1307, 1339, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_39 :
    b6r2b_03a_odBoxOk 7
      ⟨1339, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_40 :
    b6r2b_03a_odBoxOk 7
      ⟨1371, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_41 :
    b6r2b_03a_odBoxOk 7
      ⟨1403, 1435, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_42 :
    b6r2b_03a_odBoxOk 7
      ⟨1435, 1467, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_43 :
    b6r2b_03a_odBoxOk 7
      ⟨1467, 1499, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_44 :
    b6r2b_03a_odBoxOk 7
      ⟨1499, 1531, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_45 :
    b6r2b_03a_odBoxOk 7
      ⟨1531, 1563, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_46 :
    b6r2b_03a_odBoxOk 7
      ⟨1563, 1595, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_47 :
    b6r2b_03a_odBoxOk 7
      ⟨1595, 1627, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_48 :
    b6r2b_03a_odBoxOk 7
      ⟨1627, 1691, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_49 :
    b6r2b_03a_odBoxOk 7
      ⟨1691, 1755, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_50 :
    b6r2b_03a_odBoxOk 7
      ⟨1755, 1819, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_51 :
    b6r2b_03a_odBoxOk 7
      ⟨1819, 1883, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_52 :
    b6r2b_03a_odBoxOk 7
      ⟨1883, 1947, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_53 :
    b6r2b_03a_odBoxOk 7
      ⟨1947, 2011, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_54 :
    b6r2b_03a_odBoxOk 7
      ⟨2011, 2075, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_55 :
    b6r2b_03a_odBoxOk 7
      ⟨2075, 2139, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_56 :
    b6r2b_03a_odBoxOk 7
      ⟨2139, 2203, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_57 :
    b6r2b_03a_odBoxOk 7
      ⟨2203, 2267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_58 :
    b6r2b_03a_odBoxOk 7
      ⟨2267, 2331, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_59 :
    b6r2b_03a_odBoxOk 7
      ⟨2331, 2395, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_60 :
    b6r2b_03a_odBoxOk 7
      ⟨2395, 2459, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_61 :
    b6r2b_03a_odBoxOk 7
      ⟨2459, 2523, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_62 :
    b6r2b_03a_odBoxOk 7
      ⟨2523, 2587, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_63 :
    b6r2b_03a_odBoxOk 7
      ⟨2587, 2715, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_64 :
    b6r2b_03a_odBoxOk 7
      ⟨2715, 2843, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_65 :
    b6r2b_03a_odBoxOk 7
      ⟨2843, 2971, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_66 :
    b6r2b_03a_odBoxOk 7
      ⟨2971, 3099, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_67 :
    b6r2b_03a_odBoxOk 7
      ⟨3099, 3227, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_68 :
    b6r2b_03a_odBoxOk 7
      ⟨3227, 3355, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_69 :
    b6r2b_03a_odBoxOk 7
      ⟨3355, 3483, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_70 :
    b6r2b_03a_odBoxOk 7
      ⟨3483, 3611, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_71 :
    b6r2b_03a_odBoxOk 7
      ⟨3611, 3739, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_72 :
    b6r2b_03a_odBoxOk 7
      ⟨3739, 3867, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_73 :
    b6r2b_03a_odBoxOk 7
      ⟨3867, 3995, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_74 :
    b6r2b_03a_odBoxOk 7
      ⟨3995, 4123, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_75 :
    b6r2b_03a_odBoxOk 7
      ⟨4123, 4379, 128, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_76 :
    b6r2b_03a_odBoxOk 7
      ⟨4379, 4635, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_77 :
    b6r2b_03a_odBoxOk 7
      ⟨4635, 4891, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_78 :
    b6r2b_03a_odBoxOk 7
      ⟨4891, 5147, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_79 :
    b6r2b_03a_odBoxOk 7
      ⟨5147, 5403, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_80 :
    b6r2b_03a_odBoxOk 7
      ⟨5403, 5659, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_81 :
    b6r2b_03a_odBoxOk 7
      ⟨11318, 11803, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_82 :
    b6r2b_03a_odBoxOk 7
      ⟨11803, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03a_pPos b6r2b_03a_pNeg b6r2b_03a_pPosCol b6r2b_03a_pNegCol
      20722 20729 55920 55940 40000 7
      48 1
      2395 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03a_pPos b6r2b_03a_pNeg b6r2b_03a_pPosCol b6r2b_03a_pNegCol
      20722 20729 55920 55940 40000 7
      48 1
      8 1 (b6r2b_03a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_59 <|
  hr
private theorem b6r2b_03a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03a_pPos b6r2b_03a_pNeg b6r2b_03a_pPosCol b6r2b_03a_pNegCol
      20722 20729 55920 55940 40000 7
      48 1
      2395 128 b6r2b_03a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03a_od7_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_03a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03a_pPos b6r2b_03a_pNeg b6r2b_03a_pPosCol b6r2b_03a_pNegCol
      20722 20729 55920 55940 40000 7
      48 1
      8 1 b6r2b_03a_od7_boxes = true :=
  b6r2b_03a_od7_ok_s0 <|
  b6r2b_03a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
