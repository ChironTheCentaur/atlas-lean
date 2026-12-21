/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 3 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od3_s0_0 :
    pcp121_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_1 :
    pcp121_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_2 :
    pcp121_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_3 :
    pcp121_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_4 :
    pcp121_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_5 :
    pcp121_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_6 :
    pcp121_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_7 :
    pcp121_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_8 :
    pcp121_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_9 :
    pcp121_odBoxOk 3
      ⟨137, 138, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_10 :
    pcp121_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_11 :
    pcp121_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_12 :
    pcp121_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_13 :
    pcp121_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_14 :
    pcp121_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_15 :
    pcp121_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_16 :
    pcp121_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_17 :
    pcp121_odBoxOk 3
      ⟨283, 284, 64, 44, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_18 :
    pcp121_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_19 :
    pcp121_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_20 :
    pcp121_odBoxOk 3
      ⟨570, 571, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_21 :
    pcp121_odBoxOk 3
      ⟨1142, 1143, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_22 :
    pcp121_odBoxOk 3
      ⟨2286, 2287, 512, 50, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od3_s0_23 :
    pcp121_odBoxOk 3
      ⟨2287, 2288, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp121_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 16, 1, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 13, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 14, 1, true⟩, ⟨281, 282, 64, 44, 15, 1, true⟩,
   ⟨282, 283, 64, 44, 14, 4, true⟩, ⟨283, 284, 64, 44, 18, 4, true⟩,
   ⟨568, 569, 128, 44, 14, 4, true⟩, ⟨569, 570, 128, 44, 15, 4, true⟩,
   ⟨570, 571, 128, 44, 16, 4, true⟩, ⟨1142, 1143, 256, 50, 16, 4, true⟩,
   ⟨2286, 2287, 512, 50, 17, 4, true⟩, ⟨2287, 2288, 512, 50, 18, 5, true⟩]
theorem pcp121_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 3 48 1 2288 512 128 32 pcp121_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od3_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 3
        128 32 2288 512) :=
  pcp121_oddSeg 3 128 32 (by decide) 2288 512 (by decide)
    pcp121_od3_s0_boxes rfl pcp121_od3_s0_ok

theorem pcp121_od3_s1_0 :
    pcp121_odBoxOk 3
      ⟨1264, 1265, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_1 :
    pcp121_odBoxOk 3
      ⟨1265, 1267, 256, 44, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_2 :
    pcp121_odBoxOk 3
      ⟨1267, 1269, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_3 :
    pcp121_odBoxOk 3
      ⟨1269, 1271, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_4 :
    pcp121_odBoxOk 3
      ⟨1271, 1273, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_5 :
    pcp121_odBoxOk 3
      ⟨1273, 1275, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_6 :
    pcp121_odBoxOk 3
      ⟨1275, 1277, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_7 :
    pcp121_odBoxOk 3
      ⟨1277, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_8 :
    pcp121_odBoxOk 3
      ⟨1279, 1283, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_9 :
    pcp121_odBoxOk 3
      ⟨1283, 1287, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_10 :
    pcp121_odBoxOk 3
      ⟨1287, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_11 :
    pcp121_odBoxOk 3
      ⟨1291, 1295, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_12 :
    pcp121_odBoxOk 3
      ⟨1295, 1299, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_13 :
    pcp121_odBoxOk 3
      ⟨1299, 1303, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_14 :
    pcp121_odBoxOk 3
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_15 :
    pcp121_odBoxOk 3
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_16 :
    pcp121_odBoxOk 3
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_17 :
    pcp121_odBoxOk 3
      ⟨1315, 1323, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_18 :
    pcp121_odBoxOk 3
      ⟨1323, 1331, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_19 :
    pcp121_odBoxOk 3
      ⟨1331, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_20 :
    pcp121_odBoxOk 3
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_21 :
    pcp121_odBoxOk 3
      ⟨1347, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_22 :
    pcp121_odBoxOk 3
      ⟨1355, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_23 :
    pcp121_odBoxOk 3
      ⟨1363, 1371, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_24 :
    pcp121_odBoxOk 3
      ⟨1371, 1379, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_25 :
    pcp121_odBoxOk 3
      ⟨1379, 1387, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_26 :
    pcp121_odBoxOk 3
      ⟨1387, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_27 :
    pcp121_odBoxOk 3
      ⟨1403, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_28 :
    pcp121_odBoxOk 3
      ⟨1419, 1435, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_29 :
    pcp121_odBoxOk 3
      ⟨1435, 1451, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_30 :
    pcp121_odBoxOk 3
      ⟨1451, 1467, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_31 :
    pcp121_odBoxOk 3
      ⟨1467, 1483, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_32 :
    pcp121_odBoxOk 3
      ⟨1483, 1499, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_33 :
    pcp121_odBoxOk 3
      ⟨1499, 1515, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_34 :
    pcp121_odBoxOk 3
      ⟨1515, 1547, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_35 :
    pcp121_odBoxOk 3
      ⟨1547, 1579, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_36 :
    pcp121_odBoxOk 3
      ⟨1579, 1611, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_37 :
    pcp121_odBoxOk 3
      ⟨1611, 1643, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_38 :
    pcp121_odBoxOk 3
      ⟨1643, 1675, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_39 :
    pcp121_odBoxOk 3
      ⟨1675, 1707, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_40 :
    pcp121_odBoxOk 3
      ⟨1707, 1739, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_41 :
    pcp121_odBoxOk 3
      ⟨1739, 1771, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_42 :
    pcp121_odBoxOk 3
      ⟨1771, 1803, 256, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_43 :
    pcp121_odBoxOk 3
      ⟨1803, 1867, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_44 :
    pcp121_odBoxOk 3
      ⟨1867, 1931, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_45 :
    pcp121_odBoxOk 3
      ⟨1931, 1995, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_46 :
    pcp121_odBoxOk 3
      ⟨1995, 2059, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_47 :
    pcp121_odBoxOk 3
      ⟨2059, 2123, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_48 :
    pcp121_odBoxOk 3
      ⟨2123, 2187, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_49 :
    pcp121_odBoxOk 3
      ⟨2187, 2251, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_50 :
    pcp121_odBoxOk 3
      ⟨2251, 2315, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_51 :
    pcp121_odBoxOk 3
      ⟨2315, 2379, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_52 :
    pcp121_odBoxOk 3
      ⟨2379, 2443, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_53 :
    pcp121_odBoxOk 3
      ⟨2443, 2571, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_54 :
    pcp121_odBoxOk 3
      ⟨2571, 2699, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_55 :
    pcp121_odBoxOk 3
      ⟨2699, 2827, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_56 :
    pcp121_odBoxOk 3
      ⟨2827, 2955, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_57 :
    pcp121_odBoxOk 3
      ⟨2955, 3083, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_58 :
    pcp121_odBoxOk 3
      ⟨3083, 3211, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_59 :
    pcp121_odBoxOk 3
      ⟨3211, 3339, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_60 :
    pcp121_odBoxOk 3
      ⟨3339, 3467, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_61 :
    pcp121_odBoxOk 3
      ⟨3467, 3595, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_62 :
    pcp121_odBoxOk 3
      ⟨3595, 3723, 256, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_63 :
    pcp121_odBoxOk 3
      ⟨3723, 3851, 256, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_64 :
    pcp121_odBoxOk 3
      ⟨3851, 3979, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_65 :
    pcp121_odBoxOk 3
      ⟨3979, 4235, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_66 :
    pcp121_odBoxOk 3
      ⟨4235, 4491, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_67 :
    pcp121_odBoxOk 3
      ⟨4491, 4747, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_68 :
    pcp121_odBoxOk 3
      ⟨4747, 5003, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_69 :
    pcp121_odBoxOk 3
      ⟨5003, 5259, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_70 :
    pcp121_odBoxOk 3
      ⟨5259, 5515, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_71 :
    pcp121_odBoxOk 3
      ⟨5515, 5771, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_72 :
    pcp121_odBoxOk 3
      ⟨5771, 6027, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_73 :
    pcp121_odBoxOk 3
      ⟨6027, 6283, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_74 :
    pcp121_odBoxOk 3
      ⟨6283, 6539, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_75 :
    pcp121_odBoxOk 3
      ⟨6539, 6795, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_76 :
    pcp121_odBoxOk 3
      ⟨6795, 7307, 256, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_77 :
    pcp121_odBoxOk 3
      ⟨7307, 7819, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_78 :
    pcp121_odBoxOk 3
      ⟨7819, 8331, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_79 :
    pcp121_odBoxOk 3
      ⟨8331, 8843, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_80 :
    pcp121_odBoxOk 3
      ⟨8843, 9355, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_81 :
    pcp121_odBoxOk 3
      ⟨9355, 9867, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_82 :
    pcp121_odBoxOk 3
      ⟨9867, 10379, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_83 :
    pcp121_odBoxOk 3
      ⟨10379, 10891, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_84 :
    pcp121_odBoxOk 3
      ⟨10891, 11403, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od3_s1_85 :
    pcp121_odBoxOk 3
      ⟨11403, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp121_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1264, 1265, 256, 50, 18, 1, false⟩, ⟨1265, 1267, 256, 44, 18, 2, false⟩,
   ⟨1267, 1269, 256, 44, 17, 1, false⟩, ⟨1269, 1271, 256, 44, 16, 1, false⟩,
   ⟨1271, 1273, 256, 44, 15, 1, false⟩, ⟨1273, 1275, 256, 44, 14, 1, false⟩,
   ⟨1275, 1277, 256, 44, 14, 1, false⟩, ⟨1277, 1279, 256, 44, 14, 1, false⟩,
   ⟨1279, 1283, 256, 44, 17, 1, false⟩, ⟨1283, 1287, 256, 43, 14, 1, false⟩,
   ⟨1287, 1291, 256, 43, 14, 1, false⟩, ⟨1291, 1295, 256, 43, 14, 1, false⟩,
   ⟨1295, 1299, 256, 43, 13, 1, false⟩, ⟨1299, 1303, 256, 43, 13, 1, false⟩,
   ⟨1303, 1307, 256, 43, 12, 1, false⟩, ⟨1307, 1311, 256, 43, 12, 1, false⟩,
   ⟨1311, 1315, 256, 43, 12, 1, false⟩, ⟨1315, 1323, 256, 43, 14, 1, false⟩,
   ⟨1323, 1331, 256, 43, 13, 1, false⟩, ⟨1331, 1339, 256, 43, 12, 1, false⟩,
   ⟨1339, 1347, 256, 43, 12, 1, false⟩, ⟨1347, 1355, 256, 43, 11, 1, false⟩,
   ⟨1355, 1363, 256, 43, 11, 1, false⟩, ⟨1363, 1371, 256, 43, 10, 1, false⟩,
   ⟨1371, 1379, 256, 43, 10, 1, false⟩, ⟨1379, 1387, 256, 43, 10, 1, false⟩,
   ⟨1387, 1403, 256, 43, 12, 1, false⟩, ⟨1403, 1419, 256, 43, 11, 1, false⟩,
   ⟨1419, 1435, 256, 43, 10, 1, false⟩, ⟨1435, 1451, 256, 43, 10, 1, false⟩,
   ⟨1451, 1467, 256, 43, 9, 1, false⟩, ⟨1467, 1483, 256, 43, 9, 1, false⟩,
   ⟨1483, 1499, 256, 43, 9, 1, false⟩, ⟨1499, 1515, 256, 43, 8, 1, false⟩,
   ⟨1515, 1547, 256, 43, 11, 1, false⟩, ⟨1547, 1579, 256, 42, 9, 1, false⟩,
   ⟨1579, 1611, 256, 42, 8, 1, false⟩, ⟨1611, 1643, 256, 42, 8, 1, false⟩,
   ⟨1643, 1675, 256, 42, 8, 1, false⟩, ⟨1675, 1707, 256, 42, 7, 1, false⟩,
   ⟨1707, 1739, 256, 42, 7, 1, false⟩, ⟨1739, 1771, 256, 42, 7, 1, false⟩,
   ⟨1771, 1803, 256, 42, 6, 1, false⟩, ⟨1803, 1867, 256, 41, 9, 1, false⟩,
   ⟨1867, 1931, 256, 41, 7, 1, false⟩, ⟨1931, 1995, 256, 41, 7, 1, false⟩,
   ⟨1995, 2059, 256, 41, 6, 1, false⟩, ⟨2059, 2123, 256, 40, 6, 1, false⟩,
   ⟨2123, 2187, 256, 40, 6, 1, false⟩, ⟨2187, 2251, 256, 40, 6, 1, false⟩,
   ⟨2251, 2315, 256, 40, 5, 1, false⟩, ⟨2315, 2379, 256, 39, 5, 1, false⟩,
   ⟨2379, 2443, 256, 39, 5, 1, false⟩, ⟨2443, 2571, 256, 39, 8, 1, false⟩,
   ⟨2571, 2699, 256, 38, 7, 1, false⟩, ⟨2699, 2827, 256, 38, 6, 1, false⟩,
   ⟨2827, 2955, 256, 37, 6, 0, false⟩, ⟨2955, 3083, 256, 37, 6, 0, false⟩,
   ⟨3083, 3211, 256, 36, 5, 0, false⟩, ⟨3211, 3339, 256, 36, 5, 0, false⟩]
def pcp121_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨3339, 3467, 256, 35, 4, 0, false⟩, ⟨3467, 3595, 256, 35, 4, 0, false⟩,
   ⟨3595, 3723, 256, 34, 4, 0, false⟩, ⟨3723, 3851, 256, 34, 4, 0, false⟩,
   ⟨3851, 3979, 256, 33, 4, 0, false⟩, ⟨3979, 4235, 256, 33, 6, 1, false⟩,
   ⟨4235, 4491, 256, 32, 6, 0, false⟩, ⟨4491, 4747, 256, 31, 5, 0, false⟩,
   ⟨4747, 5003, 256, 30, 5, 0, false⟩, ⟨5003, 5259, 256, 29, 4, 0, false⟩,
   ⟨5259, 5515, 256, 28, 4, 0, false⟩, ⟨5515, 5771, 256, 27, 4, 0, false⟩,
   ⟨5771, 6027, 256, 26, 4, 0, false⟩, ⟨6027, 6283, 256, 25, 4, 0, false⟩,
   ⟨6283, 6539, 256, 24, 4, 0, false⟩, ⟨6539, 6795, 256, 23, 4, 0, false⟩,
   ⟨6795, 7307, 256, 22, 7, 0, false⟩, ⟨7307, 7819, 256, 20, 5, 0, false⟩,
   ⟨7819, 8331, 256, 18, 5, 0, false⟩, ⟨8331, 8843, 256, 16, 5, 0, false⟩,
   ⟨8843, 9355, 256, 14, 4, 0, false⟩, ⟨9355, 9867, 256, 12, 4, 0, false⟩,
   ⟨9867, 10379, 256, 10, 4, 0, false⟩, ⟨10379, 10891, 256, 8, 4, 0, false⟩,
   ⟨10891, 11403, 256, 6, 4, 0, false⟩, ⟨11403, 12288, 256, 4, 4, 0, false⟩]
def pcp121_od3_s1_boxes : List OddFastBox :=
  pcp121_od3_s1_boxes_c0 ++ pcp121_od3_s1_boxes_c1
private theorem pcp121_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 3 48 1 12288 256
      3339 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 3 48 1 12288 256
      1264 256 (pcp121_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_59 <|
  hr
private theorem pcp121_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 3 48 1 12288 256
      3339 256 pcp121_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od3_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp121_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 3 48 1 12288 256
      1264 256 pcp121_od3_s1_boxes = true :=
  pcp121_od3_s1_ok_s0 <|
  pcp121_od3_s1_ok_last

theorem pcp121_od3_s1 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 3
        1264 256 12288 256) :=
  pcp121_oddSeg 3 1264 256 (by decide) 12288 256 (by decide)
    pcp121_od3_s1_boxes rfl pcp121_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
