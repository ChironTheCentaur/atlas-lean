/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700bbCore

/-!
# Mixed Odd Chunk 7 for `[0.514625,0.515]x[1.373875,1.3745]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7hr2t7_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00bb_od7_0 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_1 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_2 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_3 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_4 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_5 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_6 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_7 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨136, 137, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_8 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_9 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_10 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_11 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_12 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_13 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_14 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_15 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_16 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_17 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_18 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_19 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_20 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_21 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_22 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_23 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_24 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1137, 1139, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_25 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1139, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_26 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1141, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_27 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1143, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_28 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1145, 1149, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_29 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_30 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1153, 1157, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_31 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_32 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1161, 1169, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_33 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1169, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_34 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1177, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_35 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1185, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_36 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1193, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_37 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1201, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_38 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1217, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_39 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_40 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_41 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1265, 1281, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_42 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1281, 1297, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_43 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1297, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_44 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1329, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_45 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1361, 1393, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_46 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1393, 1425, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_47 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1425, 1457, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_48 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1457, 1489, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_49 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1489, 1521, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_50 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1521, 1585, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_51 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1585, 1649, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_52 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1649, 1713, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_53 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1713, 1777, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_54 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1777, 1841, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_55 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1841, 1905, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_56 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1905, 1969, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_57 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨1969, 2033, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_58 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2033, 2097, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_59 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2097, 2225, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_60 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2225, 2353, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_61 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2353, 2481, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_62 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2481, 2609, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_63 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2609, 2737, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_64 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2737, 2865, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_65 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2865, 2993, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_66 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨2993, 3121, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_67 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨3121, 3249, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_68 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨3249, 3377, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_69 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨3377, 3633, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_70 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨3633, 3889, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_71 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨3889, 4145, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_72 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨4145, 4401, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_73 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨4401, 4657, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_74 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨4657, 4913, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_75 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨4913, 5169, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_76 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨5169, 5425, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_77 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨5425, 5681, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od7_78 :
    m7hr2t7_00bb_odBoxOk 7
      ⟨5681, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr2t7_00bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 7
      48 1 8 1 m7hr2t7_00bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
