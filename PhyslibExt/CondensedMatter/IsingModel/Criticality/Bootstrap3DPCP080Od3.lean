/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP080Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp080_od3_s0_0 :
    pcp080_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_1 :
    pcp080_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_2 :
    pcp080_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_3 :
    pcp080_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_4 :
    pcp080_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_5 :
    pcp080_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_6 :
    pcp080_odBoxOk 3
      ⟨268, 269, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_7 :
    pcp080_odBoxOk 3
      ⟨269, 270, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_8 :
    pcp080_odBoxOk 3
      ⟨540, 541, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_9 :
    pcp080_odBoxOk 3
      ⟨1082, 1083, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_10 :
    pcp080_odBoxOk 3
      ⟨4332, 4333, 1024, 50, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp080_od3_s0_11 :
    pcp080_odBoxOk 3
      ⟨4333, 4334, 1024, 50, 19, 5, true⟩ = true := by
  decide +kernel
def pcp080_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 13, 4, true⟩,
   ⟨268, 269, 64, 44, 14, 1, true⟩, ⟨269, 270, 64, 44, 14, 4, true⟩,
   ⟨540, 541, 128, 44, 14, 4, true⟩, ⟨1082, 1083, 256, 50, 16, 4, true⟩,
   ⟨4332, 4333, 1024, 50, 15, 5, true⟩, ⟨4333, 4334, 1024, 50, 19, 5, true⟩]
theorem pcp080_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 3 48 1 4334 1024 128 32 pcp080_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp080_od3_s0 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 3
        128 32 4334 1024) :=
  pcp080_oddSeg 3 128 32 (by decide) 4334 1024 (by decide)
    pcp080_od3_s0_boxes rfl pcp080_od3_s0_ok

theorem pcp080_od3_s1_0 :
    pcp080_odBoxOk 3
      ⟨2543, 2544, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_1 :
    pcp080_odBoxOk 3
      ⟨1272, 1273, 256, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_2 :
    pcp080_odBoxOk 3
      ⟨1273, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_3 :
    pcp080_odBoxOk 3
      ⟨1275, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_4 :
    pcp080_odBoxOk 3
      ⟨1279, 1287, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_5 :
    pcp080_odBoxOk 3
      ⟨1287, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_6 :
    pcp080_odBoxOk 3
      ⟨1295, 1303, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_7 :
    pcp080_odBoxOk 3
      ⟨1303, 1311, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_8 :
    pcp080_odBoxOk 3
      ⟨1311, 1319, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_9 :
    pcp080_odBoxOk 3
      ⟨1319, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_10 :
    pcp080_odBoxOk 3
      ⟨1335, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_11 :
    pcp080_odBoxOk 3
      ⟨1351, 1367, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_12 :
    pcp080_odBoxOk 3
      ⟨1367, 1383, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_13 :
    pcp080_odBoxOk 3
      ⟨1383, 1399, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_14 :
    pcp080_odBoxOk 3
      ⟨1399, 1415, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_15 :
    pcp080_odBoxOk 3
      ⟨1415, 1431, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_16 :
    pcp080_odBoxOk 3
      ⟨1431, 1447, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_17 :
    pcp080_odBoxOk 3
      ⟨1447, 1463, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_18 :
    pcp080_odBoxOk 3
      ⟨1463, 1495, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_19 :
    pcp080_odBoxOk 3
      ⟨1495, 1527, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_20 :
    pcp080_odBoxOk 3
      ⟨1527, 1559, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_21 :
    pcp080_odBoxOk 3
      ⟨1559, 1591, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_22 :
    pcp080_odBoxOk 3
      ⟨1591, 1623, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_23 :
    pcp080_odBoxOk 3
      ⟨1623, 1655, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_24 :
    pcp080_odBoxOk 3
      ⟨1655, 1687, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_25 :
    pcp080_odBoxOk 3
      ⟨1687, 1719, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_26 :
    pcp080_odBoxOk 3
      ⟨1719, 1751, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_27 :
    pcp080_odBoxOk 3
      ⟨1751, 1783, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_28 :
    pcp080_odBoxOk 3
      ⟨1783, 1815, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_29 :
    pcp080_odBoxOk 3
      ⟨1815, 1847, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_30 :
    pcp080_odBoxOk 3
      ⟨1847, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_31 :
    pcp080_odBoxOk 3
      ⟨1911, 1975, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_32 :
    pcp080_odBoxOk 3
      ⟨1975, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_33 :
    pcp080_odBoxOk 3
      ⟨2039, 2103, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_34 :
    pcp080_odBoxOk 3
      ⟨2103, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_35 :
    pcp080_odBoxOk 3
      ⟨2167, 2231, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_36 :
    pcp080_odBoxOk 3
      ⟨2231, 2295, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_37 :
    pcp080_odBoxOk 3
      ⟨2295, 2359, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_38 :
    pcp080_odBoxOk 3
      ⟨2359, 2423, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_39 :
    pcp080_odBoxOk 3
      ⟨2423, 2487, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_40 :
    pcp080_odBoxOk 3
      ⟨2487, 2551, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_41 :
    pcp080_odBoxOk 3
      ⟨2551, 2615, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_42 :
    pcp080_odBoxOk 3
      ⟨2615, 2743, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_43 :
    pcp080_odBoxOk 3
      ⟨2743, 2871, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_44 :
    pcp080_odBoxOk 3
      ⟨2871, 2999, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_45 :
    pcp080_odBoxOk 3
      ⟨2999, 3127, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_46 :
    pcp080_odBoxOk 3
      ⟨3127, 3255, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_47 :
    pcp080_odBoxOk 3
      ⟨3255, 3383, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_48 :
    pcp080_odBoxOk 3
      ⟨3383, 3511, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_49 :
    pcp080_odBoxOk 3
      ⟨3511, 3639, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_50 :
    pcp080_odBoxOk 3
      ⟨3639, 3767, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_51 :
    pcp080_odBoxOk 3
      ⟨3767, 3895, 256, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_52 :
    pcp080_odBoxOk 3
      ⟨3895, 4023, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_53 :
    pcp080_odBoxOk 3
      ⟨4023, 4151, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_54 :
    pcp080_odBoxOk 3
      ⟨4151, 4407, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_55 :
    pcp080_odBoxOk 3
      ⟨4407, 4663, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_56 :
    pcp080_odBoxOk 3
      ⟨4663, 4919, 256, 30, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_57 :
    pcp080_odBoxOk 3
      ⟨4919, 5175, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_58 :
    pcp080_odBoxOk 3
      ⟨5175, 5431, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_59 :
    pcp080_odBoxOk 3
      ⟨5431, 5687, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_60 :
    pcp080_odBoxOk 3
      ⟨5687, 5943, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_61 :
    pcp080_odBoxOk 3
      ⟨5943, 6199, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_62 :
    pcp080_odBoxOk 3
      ⟨6199, 6455, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_63 :
    pcp080_odBoxOk 3
      ⟨6455, 6711, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_64 :
    pcp080_odBoxOk 3
      ⟨6711, 6967, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_65 :
    pcp080_odBoxOk 3
      ⟨6967, 7223, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_66 :
    pcp080_odBoxOk 3
      ⟨7223, 7735, 256, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_67 :
    pcp080_odBoxOk 3
      ⟨7735, 8247, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_68 :
    pcp080_odBoxOk 3
      ⟨8247, 8759, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_69 :
    pcp080_odBoxOk 3
      ⟨8759, 9271, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_70 :
    pcp080_odBoxOk 3
      ⟨9271, 9783, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_71 :
    pcp080_odBoxOk 3
      ⟨9783, 10295, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_72 :
    pcp080_odBoxOk 3
      ⟨10295, 10807, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_73 :
    pcp080_odBoxOk 3
      ⟨10807, 11319, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_74 :
    pcp080_odBoxOk 3
      ⟨22638, 23607, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od3_s1_75 :
    pcp080_odBoxOk 3
      ⟨23607, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp080_od3_s1_boxes : List OddFastBox :=
  [⟨2543, 2544, 512, 50, 13, 1, false⟩, ⟨1272, 1273, 256, 50, 13, 1, false⟩,
   ⟨1273, 1275, 256, 44, 13, 1, false⟩, ⟨1275, 1279, 256, 44, 13, 1, false⟩,
   ⟨1279, 1287, 256, 44, 14, 1, false⟩, ⟨1287, 1295, 256, 43, 12, 1, false⟩,
   ⟨1295, 1303, 256, 43, 11, 1, false⟩, ⟨1303, 1311, 256, 43, 11, 1, false⟩,
   ⟨1311, 1319, 256, 43, 10, 1, false⟩, ⟨1319, 1335, 256, 43, 12, 1, false⟩,
   ⟨1335, 1351, 256, 43, 11, 1, false⟩, ⟨1351, 1367, 256, 43, 10, 1, false⟩,
   ⟨1367, 1383, 256, 43, 10, 1, false⟩, ⟨1383, 1399, 256, 43, 9, 1, false⟩,
   ⟨1399, 1415, 256, 43, 9, 1, false⟩, ⟨1415, 1431, 256, 43, 9, 1, false⟩,
   ⟨1431, 1447, 256, 43, 9, 1, false⟩, ⟨1447, 1463, 256, 43, 8, 1, false⟩,
   ⟨1463, 1495, 256, 43, 11, 1, false⟩, ⟨1495, 1527, 256, 43, 9, 1, false⟩,
   ⟨1527, 1559, 256, 43, 9, 1, false⟩, ⟨1559, 1591, 256, 42, 8, 1, false⟩,
   ⟨1591, 1623, 256, 42, 8, 1, false⟩, ⟨1623, 1655, 256, 42, 8, 1, false⟩,
   ⟨1655, 1687, 256, 42, 7, 1, false⟩, ⟨1687, 1719, 256, 42, 7, 1, false⟩,
   ⟨1719, 1751, 256, 42, 7, 1, false⟩, ⟨1751, 1783, 256, 42, 7, 1, false⟩,
   ⟨1783, 1815, 256, 42, 7, 1, false⟩, ⟨1815, 1847, 256, 41, 7, 1, false⟩,
   ⟨1847, 1911, 256, 41, 9, 1, false⟩, ⟨1911, 1975, 256, 41, 8, 1, false⟩,
   ⟨1975, 2039, 256, 41, 7, 1, false⟩, ⟨2039, 2103, 256, 41, 7, 1, false⟩,
   ⟨2103, 2167, 256, 40, 7, 1, false⟩, ⟨2167, 2231, 256, 40, 6, 1, false⟩,
   ⟨2231, 2295, 256, 40, 6, 1, false⟩, ⟨2295, 2359, 256, 40, 6, 1, false⟩,
   ⟨2359, 2423, 256, 39, 5, 1, false⟩, ⟨2423, 2487, 256, 39, 5, 1, false⟩,
   ⟨2487, 2551, 256, 39, 5, 1, false⟩, ⟨2551, 2615, 256, 39, 5, 1, false⟩,
   ⟨2615, 2743, 256, 38, 8, 1, false⟩, ⟨2743, 2871, 256, 38, 7, 1, false⟩,
   ⟨2871, 2999, 256, 37, 6, 1, false⟩, ⟨2999, 3127, 256, 37, 6, 1, false⟩,
   ⟨3127, 3255, 256, 36, 5, 1, false⟩, ⟨3255, 3383, 256, 36, 5, 1, false⟩,
   ⟨3383, 3511, 256, 35, 5, 1, false⟩, ⟨3511, 3639, 256, 35, 5, 1, false⟩,
   ⟨3639, 3767, 256, 34, 5, 1, false⟩, ⟨3767, 3895, 256, 34, 4, 1, false⟩,
   ⟨3895, 4023, 256, 33, 6, 0, false⟩, ⟨4023, 4151, 256, 33, 5, 0, false⟩,
   ⟨4151, 4407, 256, 32, 7, 1, false⟩, ⟨4407, 4663, 256, 31, 6, 1, false⟩,
   ⟨4663, 4919, 256, 30, 9, 0, false⟩, ⟨4919, 5175, 256, 29, 6, 0, false⟩,
   ⟨5175, 5431, 256, 28, 5, 0, false⟩, ⟨5431, 5687, 256, 27, 5, 0, false⟩,
   ⟨5687, 5943, 256, 26, 5, 0, false⟩, ⟨5943, 6199, 256, 25, 4, 0, false⟩,
   ⟨6199, 6455, 256, 24, 4, 0, false⟩, ⟨6455, 6711, 256, 23, 4, 0, false⟩,
   ⟨6711, 6967, 256, 22, 4, 0, false⟩, ⟨6967, 7223, 256, 21, 4, 0, false⟩,
   ⟨7223, 7735, 256, 20, 7, 0, false⟩, ⟨7735, 8247, 256, 18, 5, 0, false⟩,
   ⟨8247, 8759, 256, 16, 5, 0, false⟩, ⟨8759, 9271, 256, 14, 5, 0, false⟩,
   ⟨9271, 9783, 256, 12, 5, 0, false⟩, ⟨9783, 10295, 256, 10, 4, 0, false⟩,
   ⟨10295, 10807, 256, 8, 4, 0, false⟩, ⟨10807, 11319, 256, 6, 4, 0, false⟩,
   ⟨22638, 23607, 512, 4, 3, 0, false⟩, ⟨23607, 24576, 512, 2, 2, 0, false⟩]
theorem pcp080_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 3 48 1 24576 512 2543 512 pcp080_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp080_od3_s1 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 3
        2543 512 24576 512) :=
  pcp080_oddSeg 3 2543 512 (by decide) 24576 512 (by decide)
    pcp080_od3_s1_boxes rfl pcp080_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
