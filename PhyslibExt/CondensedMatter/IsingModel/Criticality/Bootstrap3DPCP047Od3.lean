/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od3_s0_0 :
    pcp047_odBoxOk 3
      ⟨257, 258, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_1 :
    pcp047_odBoxOk 3
      ⟨129, 130, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_2 :
    pcp047_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_3 :
    pcp047_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_4 :
    pcp047_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_5 :
    pcp047_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_6 :
    pcp047_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_7 :
    pcp047_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_8 :
    pcp047_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_9 :
    pcp047_odBoxOk 3
      ⟨137, 138, 32, 44, 18, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_10 :
    pcp047_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_11 :
    pcp047_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_12 :
    pcp047_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_13 :
    pcp047_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_14 :
    pcp047_odBoxOk 3
      ⟨280, 281, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_15 :
    pcp047_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_16 :
    pcp047_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_17 :
    pcp047_odBoxOk 3
      ⟨564, 565, 128, 44, 18, 5, true⟩ = true := by
  decide +kernel
theorem pcp047_od3_s0_18 :
    pcp047_odBoxOk 3
      ⟨2260, 2261, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp047_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 15, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 18, 1, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 13, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 18, 1, true⟩, ⟨562, 563, 128, 44, 15, 1, true⟩,
   ⟨563, 564, 128, 44, 14, 4, true⟩, ⟨564, 565, 128, 44, 18, 5, true⟩,
   ⟨2260, 2261, 512, 50, 18, 5, true⟩]
theorem pcp047_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 2261 512 257 64 pcp047_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od3_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 3
        257 64 2261 512) :=
  pcp047_oddSeg 3 257 64 (by decide) 2261 512 (by decide)
    pcp047_od3_s0_boxes rfl pcp047_od3_s0_ok

theorem pcp047_od3_s1_0 :
    pcp047_odBoxOk 3
      ⟨2501, 2502, 512, 50, 20, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_1 :
    pcp047_odBoxOk 3
      ⟨1251, 1252, 256, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_2 :
    pcp047_odBoxOk 3
      ⟨1252, 1253, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_3 :
    pcp047_odBoxOk 3
      ⟨1253, 1254, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_4 :
    pcp047_odBoxOk 3
      ⟨1254, 1255, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_5 :
    pcp047_odBoxOk 3
      ⟨1255, 1257, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_6 :
    pcp047_odBoxOk 3
      ⟨1257, 1259, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_7 :
    pcp047_odBoxOk 3
      ⟨1259, 1261, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_8 :
    pcp047_odBoxOk 3
      ⟨1261, 1263, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_9 :
    pcp047_odBoxOk 3
      ⟨1263, 1265, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_10 :
    pcp047_odBoxOk 3
      ⟨1265, 1267, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_11 :
    pcp047_odBoxOk 3
      ⟨1267, 1269, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_12 :
    pcp047_odBoxOk 3
      ⟨1269, 1271, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_13 :
    pcp047_odBoxOk 3
      ⟨1271, 1273, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_14 :
    pcp047_odBoxOk 3
      ⟨1273, 1275, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_15 :
    pcp047_odBoxOk 3
      ⟨1275, 1277, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_16 :
    pcp047_odBoxOk 3
      ⟨1277, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_17 :
    pcp047_odBoxOk 3
      ⟨1279, 1281, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_18 :
    pcp047_odBoxOk 3
      ⟨1281, 1283, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_19 :
    pcp047_odBoxOk 3
      ⟨1283, 1285, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_20 :
    pcp047_odBoxOk 3
      ⟨1285, 1287, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_21 :
    pcp047_odBoxOk 3
      ⟨1287, 1289, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_22 :
    pcp047_odBoxOk 3
      ⟨1289, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_23 :
    pcp047_odBoxOk 3
      ⟨1291, 1293, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_24 :
    pcp047_odBoxOk 3
      ⟨1293, 1295, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_25 :
    pcp047_odBoxOk 3
      ⟨1295, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_26 :
    pcp047_odBoxOk 3
      ⟨1297, 1299, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_27 :
    pcp047_odBoxOk 3
      ⟨1299, 1301, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_28 :
    pcp047_odBoxOk 3
      ⟨1301, 1303, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_29 :
    pcp047_odBoxOk 3
      ⟨1303, 1305, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_30 :
    pcp047_odBoxOk 3
      ⟨1305, 1307, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_31 :
    pcp047_odBoxOk 3
      ⟨1307, 1309, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_32 :
    pcp047_odBoxOk 3
      ⟨1309, 1311, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_33 :
    pcp047_odBoxOk 3
      ⟨1311, 1313, 256, 43, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_34 :
    pcp047_odBoxOk 3
      ⟨1313, 1314, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_35 :
    pcp047_odBoxOk 3
      ⟨1314, 1315, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_36 :
    pcp047_odBoxOk 3
      ⟨1315, 1316, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_37 :
    pcp047_odBoxOk 3
      ⟨1316, 1317, 256, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_38 :
    pcp047_odBoxOk 3
      ⟨2634, 2635, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s1_39 :
    pcp047_odBoxOk 3
      ⟨2635, 2636, 512, 49, 20, 2, false⟩ = true := by
  decide +kernel
def pcp047_od3_s1_boxes : List OddFastBox :=
  [⟨2501, 2502, 512, 50, 20, 2, false⟩, ⟨1251, 1252, 256, 50, 18, 2, false⟩,
   ⟨1252, 1253, 256, 50, 18, 1, false⟩, ⟨1253, 1254, 256, 50, 16, 1, false⟩,
   ⟨1254, 1255, 256, 50, 16, 1, false⟩, ⟨1255, 1257, 256, 44, 17, 2, false⟩,
   ⟨1257, 1259, 256, 44, 16, 1, false⟩, ⟨1259, 1261, 256, 44, 16, 1, false⟩,
   ⟨1261, 1263, 256, 44, 15, 1, false⟩, ⟨1263, 1265, 256, 44, 15, 1, false⟩,
   ⟨1265, 1267, 256, 44, 15, 1, false⟩, ⟨1267, 1269, 256, 44, 14, 1, false⟩,
   ⟨1269, 1271, 256, 44, 14, 1, false⟩, ⟨1271, 1273, 256, 44, 14, 1, false⟩,
   ⟨1273, 1275, 256, 44, 14, 1, false⟩, ⟨1275, 1277, 256, 44, 14, 1, false⟩,
   ⟨1277, 1279, 256, 44, 14, 1, false⟩, ⟨1279, 1281, 256, 44, 14, 1, false⟩,
   ⟨1281, 1283, 256, 43, 14, 1, false⟩, ⟨1283, 1285, 256, 43, 14, 1, false⟩,
   ⟨1285, 1287, 256, 43, 14, 1, false⟩, ⟨1287, 1289, 256, 43, 14, 1, false⟩,
   ⟨1289, 1291, 256, 43, 14, 1, false⟩, ⟨1291, 1293, 256, 43, 14, 1, false⟩,
   ⟨1293, 1295, 256, 43, 14, 1, false⟩, ⟨1295, 1297, 256, 43, 14, 1, false⟩,
   ⟨1297, 1299, 256, 43, 14, 1, false⟩, ⟨1299, 1301, 256, 43, 14, 1, false⟩,
   ⟨1301, 1303, 256, 43, 15, 1, false⟩, ⟨1303, 1305, 256, 43, 15, 1, false⟩,
   ⟨1305, 1307, 256, 43, 15, 1, false⟩, ⟨1307, 1309, 256, 43, 16, 1, false⟩,
   ⟨1309, 1311, 256, 43, 16, 1, false⟩, ⟨1311, 1313, 256, 43, 18, 2, false⟩,
   ⟨1313, 1314, 256, 49, 16, 1, false⟩, ⟨1314, 1315, 256, 49, 16, 1, false⟩,
   ⟨1315, 1316, 256, 49, 16, 1, false⟩, ⟨1316, 1317, 256, 49, 17, 2, false⟩,
   ⟨2634, 2635, 512, 49, 17, 2, false⟩, ⟨2635, 2636, 512, 49, 20, 2, false⟩]
theorem pcp047_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 2636 512 2501 512 pcp047_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s1_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od3_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 3
        2501 512 2636 512) :=
  pcp047_oddSeg 3 2501 512 (by decide) 2636 512 (by decide)
    pcp047_od3_s1_boxes rfl pcp047_od3_s1_ok

theorem pcp047_od3_s2_0 :
    pcp047_odBoxOk 3
      ⟨1394, 1395, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_1 :
    pcp047_odBoxOk 3
      ⟨1395, 1397, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_2 :
    pcp047_odBoxOk 3
      ⟨1397, 1399, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_3 :
    pcp047_odBoxOk 3
      ⟨1399, 1401, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_4 :
    pcp047_odBoxOk 3
      ⟨1401, 1403, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_5 :
    pcp047_odBoxOk 3
      ⟨1403, 1407, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_6 :
    pcp047_odBoxOk 3
      ⟨1407, 1411, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_7 :
    pcp047_odBoxOk 3
      ⟨1411, 1415, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_8 :
    pcp047_odBoxOk 3
      ⟨1415, 1419, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_9 :
    pcp047_odBoxOk 3
      ⟨1419, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_10 :
    pcp047_odBoxOk 3
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_11 :
    pcp047_odBoxOk 3
      ⟨1427, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_12 :
    pcp047_odBoxOk 3
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_13 :
    pcp047_odBoxOk 3
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_14 :
    pcp047_odBoxOk 3
      ⟨1439, 1447, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_15 :
    pcp047_odBoxOk 3
      ⟨1447, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_16 :
    pcp047_odBoxOk 3
      ⟨1455, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_17 :
    pcp047_odBoxOk 3
      ⟨1463, 1471, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_18 :
    pcp047_odBoxOk 3
      ⟨1471, 1479, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_19 :
    pcp047_odBoxOk 3
      ⟨1479, 1487, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_20 :
    pcp047_odBoxOk 3
      ⟨1487, 1495, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_21 :
    pcp047_odBoxOk 3
      ⟨1495, 1503, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_22 :
    pcp047_odBoxOk 3
      ⟨1503, 1511, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_23 :
    pcp047_odBoxOk 3
      ⟨1511, 1519, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_24 :
    pcp047_odBoxOk 3
      ⟨1519, 1527, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_25 :
    pcp047_odBoxOk 3
      ⟨1527, 1543, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_26 :
    pcp047_odBoxOk 3
      ⟨1543, 1559, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_27 :
    pcp047_odBoxOk 3
      ⟨1559, 1575, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_28 :
    pcp047_odBoxOk 3
      ⟨1575, 1591, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_29 :
    pcp047_odBoxOk 3
      ⟨1591, 1607, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_30 :
    pcp047_odBoxOk 3
      ⟨1607, 1623, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_31 :
    pcp047_odBoxOk 3
      ⟨1623, 1639, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_32 :
    pcp047_odBoxOk 3
      ⟨1639, 1655, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_33 :
    pcp047_odBoxOk 3
      ⟨1655, 1671, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_34 :
    pcp047_odBoxOk 3
      ⟨1671, 1687, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_35 :
    pcp047_odBoxOk 3
      ⟨1687, 1703, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_36 :
    pcp047_odBoxOk 3
      ⟨1703, 1719, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_37 :
    pcp047_odBoxOk 3
      ⟨1719, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_38 :
    pcp047_odBoxOk 3
      ⟨1751, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_39 :
    pcp047_odBoxOk 3
      ⟨1783, 1815, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_40 :
    pcp047_odBoxOk 3
      ⟨1815, 1847, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_41 :
    pcp047_odBoxOk 3
      ⟨1847, 1879, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_42 :
    pcp047_odBoxOk 3
      ⟨1879, 1911, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_43 :
    pcp047_odBoxOk 3
      ⟨1911, 1943, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_44 :
    pcp047_odBoxOk 3
      ⟨1943, 1975, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_45 :
    pcp047_odBoxOk 3
      ⟨1975, 2007, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_46 :
    pcp047_odBoxOk 3
      ⟨2007, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_47 :
    pcp047_odBoxOk 3
      ⟨2039, 2071, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_48 :
    pcp047_odBoxOk 3
      ⟨2071, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_49 :
    pcp047_odBoxOk 3
      ⟨2103, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_50 :
    pcp047_odBoxOk 3
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_51 :
    pcp047_odBoxOk 3
      ⟨2167, 2199, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_52 :
    pcp047_odBoxOk 3
      ⟨2199, 2231, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_53 :
    pcp047_odBoxOk 3
      ⟨2231, 2263, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_54 :
    pcp047_odBoxOk 3
      ⟨2263, 2327, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_55 :
    pcp047_odBoxOk 3
      ⟨2327, 2391, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_56 :
    pcp047_odBoxOk 3
      ⟨2391, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_57 :
    pcp047_odBoxOk 3
      ⟨2455, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_58 :
    pcp047_odBoxOk 3
      ⟨2519, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_59 :
    pcp047_odBoxOk 3
      ⟨2583, 2647, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_60 :
    pcp047_odBoxOk 3
      ⟨2647, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_61 :
    pcp047_odBoxOk 3
      ⟨2711, 2775, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_62 :
    pcp047_odBoxOk 3
      ⟨2775, 2839, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_63 :
    pcp047_odBoxOk 3
      ⟨2839, 2903, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_64 :
    pcp047_odBoxOk 3
      ⟨2903, 2967, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_65 :
    pcp047_odBoxOk 3
      ⟨2967, 3031, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_66 :
    pcp047_odBoxOk 3
      ⟨3031, 3095, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_67 :
    pcp047_odBoxOk 3
      ⟨3095, 3159, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_68 :
    pcp047_odBoxOk 3
      ⟨3159, 3223, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_69 :
    pcp047_odBoxOk 3
      ⟨3223, 3287, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_70 :
    pcp047_odBoxOk 3
      ⟨3287, 3351, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_71 :
    pcp047_odBoxOk 3
      ⟨3351, 3415, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_72 :
    pcp047_odBoxOk 3
      ⟨3415, 3479, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_73 :
    pcp047_odBoxOk 3
      ⟨3479, 3543, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_74 :
    pcp047_odBoxOk 3
      ⟨3543, 3607, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_75 :
    pcp047_odBoxOk 3
      ⟨3607, 3735, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_76 :
    pcp047_odBoxOk 3
      ⟨3735, 3863, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_77 :
    pcp047_odBoxOk 3
      ⟨3863, 3991, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_78 :
    pcp047_odBoxOk 3
      ⟨3991, 4119, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_79 :
    pcp047_odBoxOk 3
      ⟨4119, 4247, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_80 :
    pcp047_odBoxOk 3
      ⟨4247, 4375, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_81 :
    pcp047_odBoxOk 3
      ⟨4375, 4503, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_82 :
    pcp047_odBoxOk 3
      ⟨4503, 4631, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_83 :
    pcp047_odBoxOk 3
      ⟨4631, 4759, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_84 :
    pcp047_odBoxOk 3
      ⟨4759, 4887, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_85 :
    pcp047_odBoxOk 3
      ⟨4887, 5015, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_86 :
    pcp047_odBoxOk 3
      ⟨5015, 5143, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_87 :
    pcp047_odBoxOk 3
      ⟨5143, 5399, 256, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_88 :
    pcp047_odBoxOk 3
      ⟨5399, 5655, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_89 :
    pcp047_odBoxOk 3
      ⟨5655, 5911, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_90 :
    pcp047_odBoxOk 3
      ⟨5911, 6167, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_91 :
    pcp047_odBoxOk 3
      ⟨6167, 6423, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_92 :
    pcp047_odBoxOk 3
      ⟨6423, 6679, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_93 :
    pcp047_odBoxOk 3
      ⟨6679, 6935, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_94 :
    pcp047_odBoxOk 3
      ⟨6935, 7191, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_95 :
    pcp047_odBoxOk 3
      ⟨7191, 7447, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_96 :
    pcp047_odBoxOk 3
      ⟨7447, 7959, 256, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_97 :
    pcp047_odBoxOk 3
      ⟨7959, 8471, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_98 :
    pcp047_odBoxOk 3
      ⟨8471, 8983, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_99 :
    pcp047_odBoxOk 3
      ⟨8983, 9495, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_100 :
    pcp047_odBoxOk 3
      ⟨9495, 10007, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_101 :
    pcp047_odBoxOk 3
      ⟨10007, 10519, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_102 :
    pcp047_odBoxOk 3
      ⟨10519, 11031, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_103 :
    pcp047_odBoxOk 3
      ⟨11031, 11543, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od3_s2_104 :
    pcp047_odBoxOk 3
      ⟨11543, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp047_od3_s2_boxes_c0 : List OddFastBox :=
  [⟨1394, 1395, 256, 49, 16, 1, false⟩, ⟨1395, 1397, 256, 43, 16, 1, false⟩,
   ⟨1397, 1399, 256, 43, 14, 1, false⟩, ⟨1399, 1401, 256, 43, 14, 1, false⟩,
   ⟨1401, 1403, 256, 43, 14, 1, false⟩, ⟨1403, 1407, 256, 43, 16, 1, false⟩,
   ⟨1407, 1411, 256, 43, 14, 1, false⟩, ⟨1411, 1415, 256, 43, 13, 1, false⟩,
   ⟨1415, 1419, 256, 43, 13, 1, false⟩, ⟨1419, 1423, 256, 43, 12, 1, false⟩,
   ⟨1423, 1427, 256, 43, 12, 1, false⟩, ⟨1427, 1431, 256, 43, 12, 1, false⟩,
   ⟨1431, 1435, 256, 43, 12, 1, false⟩, ⟨1435, 1439, 256, 43, 12, 1, false⟩,
   ⟨1439, 1447, 256, 43, 13, 1, false⟩, ⟨1447, 1455, 256, 43, 12, 1, false⟩,
   ⟨1455, 1463, 256, 43, 12, 1, false⟩, ⟨1463, 1471, 256, 43, 11, 1, false⟩,
   ⟨1471, 1479, 256, 43, 11, 1, false⟩, ⟨1479, 1487, 256, 43, 11, 1, false⟩,
   ⟨1487, 1495, 256, 43, 10, 1, false⟩, ⟨1495, 1503, 256, 43, 10, 1, false⟩,
   ⟨1503, 1511, 256, 43, 10, 1, false⟩, ⟨1511, 1519, 256, 43, 10, 1, false⟩,
   ⟨1519, 1527, 256, 43, 10, 1, false⟩, ⟨1527, 1543, 256, 43, 12, 1, false⟩,
   ⟨1543, 1559, 256, 42, 11, 1, false⟩, ⟨1559, 1575, 256, 42, 10, 1, false⟩,
   ⟨1575, 1591, 256, 42, 10, 1, false⟩, ⟨1591, 1607, 256, 42, 9, 1, false⟩,
   ⟨1607, 1623, 256, 42, 9, 1, false⟩, ⟨1623, 1639, 256, 42, 9, 1, false⟩,
   ⟨1639, 1655, 256, 42, 9, 1, false⟩, ⟨1655, 1671, 256, 42, 9, 1, false⟩,
   ⟨1671, 1687, 256, 42, 8, 1, false⟩, ⟨1687, 1703, 256, 42, 8, 1, false⟩,
   ⟨1703, 1719, 256, 42, 8, 1, false⟩, ⟨1719, 1751, 256, 42, 11, 1, false⟩,
   ⟨1751, 1783, 256, 42, 9, 1, false⟩, ⟨1783, 1815, 256, 42, 9, 1, false⟩,
   ⟨1815, 1847, 256, 41, 8, 1, false⟩, ⟨1847, 1879, 256, 41, 8, 1, false⟩,
   ⟨1879, 1911, 256, 41, 8, 1, false⟩, ⟨1911, 1943, 256, 41, 7, 1, false⟩,
   ⟨1943, 1975, 256, 41, 7, 1, false⟩, ⟨1975, 2007, 256, 41, 7, 1, false⟩,
   ⟨2007, 2039, 256, 41, 7, 1, false⟩, ⟨2039, 2071, 256, 41, 7, 1, false⟩,
   ⟨2071, 2103, 256, 40, 7, 1, false⟩, ⟨2103, 2135, 256, 40, 7, 1, false⟩,
   ⟨2135, 2167, 256, 40, 7, 1, false⟩, ⟨2167, 2199, 256, 40, 6, 1, false⟩,
   ⟨2199, 2231, 256, 40, 6, 1, false⟩, ⟨2231, 2263, 256, 40, 6, 1, false⟩,
   ⟨2263, 2327, 256, 40, 9, 1, false⟩, ⟨2327, 2391, 256, 39, 8, 1, false⟩,
   ⟨2391, 2455, 256, 39, 7, 1, false⟩, ⟨2455, 2519, 256, 39, 7, 1, false⟩,
   ⟨2519, 2583, 256, 39, 7, 1, false⟩, ⟨2583, 2647, 256, 38, 7, 1, false⟩]
def pcp047_od3_s2_boxes_c1 : List OddFastBox :=
  [⟨2647, 2711, 256, 38, 7, 1, false⟩, ⟨2711, 2775, 256, 38, 7, 1, false⟩,
   ⟨2775, 2839, 256, 38, 6, 1, false⟩, ⟨2839, 2903, 256, 37, 6, 1, false⟩,
   ⟨2903, 2967, 256, 37, 6, 1, false⟩, ⟨2967, 3031, 256, 37, 6, 1, false⟩,
   ⟨3031, 3095, 256, 37, 6, 1, false⟩, ⟨3095, 3159, 256, 36, 5, 1, false⟩,
   ⟨3159, 3223, 256, 36, 5, 1, false⟩, ⟨3223, 3287, 256, 36, 5, 1, false⟩,
   ⟨3287, 3351, 256, 36, 5, 1, false⟩, ⟨3351, 3415, 256, 35, 5, 1, false⟩,
   ⟨3415, 3479, 256, 35, 5, 1, false⟩, ⟨3479, 3543, 256, 35, 5, 1, false⟩,
   ⟨3543, 3607, 256, 35, 5, 1, false⟩, ⟨3607, 3735, 256, 34, 7, 1, false⟩,
   ⟨3735, 3863, 256, 34, 6, 1, false⟩, ⟨3863, 3991, 256, 33, 6, 1, false⟩,
   ⟨3991, 4119, 256, 33, 6, 1, false⟩, ⟨4119, 4247, 256, 32, 5, 1, false⟩,
   ⟨4247, 4375, 256, 32, 5, 1, false⟩, ⟨4375, 4503, 256, 31, 6, 0, false⟩,
   ⟨4503, 4631, 256, 31, 5, 0, false⟩, ⟨4631, 4759, 256, 30, 5, 0, false⟩,
   ⟨4759, 4887, 256, 30, 5, 0, false⟩, ⟨4887, 5015, 256, 29, 5, 0, false⟩,
   ⟨5015, 5143, 256, 29, 4, 0, false⟩, ⟨5143, 5399, 256, 28, 7, 1, false⟩,
   ⟨5399, 5655, 256, 27, 6, 0, false⟩, ⟨5655, 5911, 256, 26, 5, 0, false⟩,
   ⟨5911, 6167, 256, 25, 5, 0, false⟩, ⟨6167, 6423, 256, 24, 5, 0, false⟩,
   ⟨6423, 6679, 256, 23, 4, 0, false⟩, ⟨6679, 6935, 256, 22, 4, 0, false⟩,
   ⟨6935, 7191, 256, 21, 4, 0, false⟩, ⟨7191, 7447, 256, 20, 4, 0, false⟩,
   ⟨7447, 7959, 256, 19, 8, 1, false⟩, ⟨7959, 8471, 256, 17, 6, 0, false⟩,
   ⟨8471, 8983, 256, 15, 5, 0, false⟩, ⟨8983, 9495, 256, 13, 5, 0, false⟩,
   ⟨9495, 10007, 256, 11, 5, 0, false⟩, ⟨10007, 10519, 256, 9, 4, 0, false⟩,
   ⟨10519, 11031, 256, 7, 4, 0, false⟩, ⟨11031, 11543, 256, 5, 4, 0, false⟩,
   ⟨11543, 12288, 256, 3, 3, 0, false⟩]
def pcp047_od3_s2_boxes : List OddFastBox :=
  pcp047_od3_s2_boxes_c0 ++ pcp047_od3_s2_boxes_c1
private theorem pcp047_od3_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 12288 256
      2647 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 12288 256
      1394 256 (pcp047_od3_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_59 <|
  hr
private theorem pcp047_od3_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 12288 256
      2647 256 pcp047_od3_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od3_s2_104 <|
  checkOddSegFast_nil (by decide)
theorem pcp047_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 3 48 1 12288 256
      1394 256 pcp047_od3_s2_boxes = true :=
  pcp047_od3_s2_ok_s0 <|
  pcp047_od3_s2_ok_last

theorem pcp047_od3_s2 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 3
        1394 256 12288 256) :=
  pcp047_oddSeg 3 1394 256 (by decide) 12288 256 (by decide)
    pcp047_od3_s2_boxes rfl pcp047_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
