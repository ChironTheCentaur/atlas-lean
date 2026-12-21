/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP075Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[509/400,513/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp075_od2_s0_0 :
    pcp075_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_1 :
    pcp075_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_2 :
    pcp075_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_3 :
    pcp075_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_4 :
    pcp075_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_5 :
    pcp075_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_6 :
    pcp075_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_7 :
    pcp075_odBoxOk 2
      ⟨217, 218, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp075_od2_s0_8 :
    pcp075_odBoxOk 2
      ⟨872, 873, 256, 51, 16, 5, true⟩ = true := by
  decide +kernel
def pcp075_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 13, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 13, 1, true⟩, ⟨216, 217, 64, 45, 13, 1, true⟩,
   ⟨217, 218, 64, 45, 15, 4, true⟩, ⟨872, 873, 256, 51, 16, 5, true⟩]
theorem pcp075_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 2 48 1 873 256 24 8 pcp075_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp075_od2_s0 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 2
        24 8 873 256) :=
  pcp075_oddSeg 2 24 8 (by decide) 873 256 (by decide)
    pcp075_od2_s0_boxes rfl pcp075_od2_s0_ok

theorem pcp075_od2_s1_0 :
    pcp075_odBoxOk 2
      ⟨1249, 1251, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_1 :
    pcp075_odBoxOk 2
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_2 :
    pcp075_odBoxOk 2
      ⟨1255, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_3 :
    pcp075_odBoxOk 2
      ⟨1263, 1271, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_4 :
    pcp075_odBoxOk 2
      ⟨1271, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_5 :
    pcp075_odBoxOk 2
      ⟨1279, 1287, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_6 :
    pcp075_odBoxOk 2
      ⟨1287, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_7 :
    pcp075_odBoxOk 2
      ⟨1303, 1319, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_8 :
    pcp075_odBoxOk 2
      ⟨1319, 1335, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_9 :
    pcp075_odBoxOk 2
      ⟨1335, 1351, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_10 :
    pcp075_odBoxOk 2
      ⟨1351, 1367, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_11 :
    pcp075_odBoxOk 2
      ⟨1367, 1383, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_12 :
    pcp075_odBoxOk 2
      ⟨1383, 1399, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_13 :
    pcp075_odBoxOk 2
      ⟨1399, 1415, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_14 :
    pcp075_odBoxOk 2
      ⟨1415, 1431, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_15 :
    pcp075_odBoxOk 2
      ⟨1431, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_16 :
    pcp075_odBoxOk 2
      ⟨1463, 1495, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_17 :
    pcp075_odBoxOk 2
      ⟨1495, 1527, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_18 :
    pcp075_odBoxOk 2
      ⟨1527, 1559, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_19 :
    pcp075_odBoxOk 2
      ⟨1559, 1591, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_20 :
    pcp075_odBoxOk 2
      ⟨1591, 1623, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_21 :
    pcp075_odBoxOk 2
      ⟨1623, 1655, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_22 :
    pcp075_odBoxOk 2
      ⟨1655, 1687, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_23 :
    pcp075_odBoxOk 2
      ⟨1687, 1719, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_24 :
    pcp075_odBoxOk 2
      ⟨1719, 1751, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_25 :
    pcp075_odBoxOk 2
      ⟨1751, 1783, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_26 :
    pcp075_odBoxOk 2
      ⟨1783, 1815, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_27 :
    pcp075_odBoxOk 2
      ⟨1815, 1847, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_28 :
    pcp075_odBoxOk 2
      ⟨1847, 1879, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_29 :
    pcp075_odBoxOk 2
      ⟨1879, 1911, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_30 :
    pcp075_odBoxOk 2
      ⟨1911, 1943, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_31 :
    pcp075_odBoxOk 2
      ⟨1943, 1975, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_32 :
    pcp075_odBoxOk 2
      ⟨1975, 2007, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_33 :
    pcp075_odBoxOk 2
      ⟨2007, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_34 :
    pcp075_odBoxOk 2
      ⟨2039, 2071, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_35 :
    pcp075_odBoxOk 2
      ⟨2071, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_36 :
    pcp075_odBoxOk 2
      ⟨2103, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_37 :
    pcp075_odBoxOk 2
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_38 :
    pcp075_odBoxOk 2
      ⟨2167, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_39 :
    pcp075_odBoxOk 2
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_40 :
    pcp075_odBoxOk 2
      ⟨2231, 2263, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_41 :
    pcp075_odBoxOk 2
      ⟨2263, 2327, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_42 :
    pcp075_odBoxOk 2
      ⟨2327, 2391, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_43 :
    pcp075_odBoxOk 2
      ⟨2391, 2455, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_44 :
    pcp075_odBoxOk 2
      ⟨2455, 2519, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_45 :
    pcp075_odBoxOk 2
      ⟨2519, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_46 :
    pcp075_odBoxOk 2
      ⟨2583, 2647, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_47 :
    pcp075_odBoxOk 2
      ⟨2647, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_48 :
    pcp075_odBoxOk 2
      ⟨2711, 2775, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_49 :
    pcp075_odBoxOk 2
      ⟨2775, 2839, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_50 :
    pcp075_odBoxOk 2
      ⟨2839, 2903, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_51 :
    pcp075_odBoxOk 2
      ⟨2903, 2967, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_52 :
    pcp075_odBoxOk 2
      ⟨2967, 3031, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_53 :
    pcp075_odBoxOk 2
      ⟨3031, 3095, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_54 :
    pcp075_odBoxOk 2
      ⟨3095, 3159, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_55 :
    pcp075_odBoxOk 2
      ⟨3159, 3223, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_56 :
    pcp075_odBoxOk 2
      ⟨3223, 3287, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_57 :
    pcp075_odBoxOk 2
      ⟨3287, 3415, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_58 :
    pcp075_odBoxOk 2
      ⟨3415, 3543, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_59 :
    pcp075_odBoxOk 2
      ⟨3543, 3671, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_60 :
    pcp075_odBoxOk 2
      ⟨3671, 3799, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_61 :
    pcp075_odBoxOk 2
      ⟨3799, 3927, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_62 :
    pcp075_odBoxOk 2
      ⟨3927, 4055, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_63 :
    pcp075_odBoxOk 2
      ⟨4055, 4183, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_64 :
    pcp075_odBoxOk 2
      ⟨4183, 4311, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_65 :
    pcp075_odBoxOk 2
      ⟨4311, 4439, 256, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_66 :
    pcp075_odBoxOk 2
      ⟨4439, 4567, 256, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_67 :
    pcp075_odBoxOk 2
      ⟨4567, 4823, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_68 :
    pcp075_odBoxOk 2
      ⟨4823, 5079, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_69 :
    pcp075_odBoxOk 2
      ⟨5079, 5335, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_70 :
    pcp075_odBoxOk 2
      ⟨5335, 5591, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_71 :
    pcp075_odBoxOk 2
      ⟨5591, 5847, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_72 :
    pcp075_odBoxOk 2
      ⟨5847, 6103, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_73 :
    pcp075_odBoxOk 2
      ⟨6103, 6359, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_74 :
    pcp075_odBoxOk 2
      ⟨6359, 6615, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_75 :
    pcp075_odBoxOk 2
      ⟨6615, 6871, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_76 :
    pcp075_odBoxOk 2
      ⟨6871, 7383, 256, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_77 :
    pcp075_odBoxOk 2
      ⟨7383, 7895, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_78 :
    pcp075_odBoxOk 2
      ⟨7895, 8407, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_79 :
    pcp075_odBoxOk 2
      ⟨8407, 8919, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_80 :
    pcp075_odBoxOk 2
      ⟨8919, 9431, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_81 :
    pcp075_odBoxOk 2
      ⟨9431, 9943, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_82 :
    pcp075_odBoxOk 2
      ⟨9943, 10455, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_83 :
    pcp075_odBoxOk 2
      ⟨10455, 10967, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_84 :
    pcp075_odBoxOk 2
      ⟨10967, 11479, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od2_s1_85 :
    pcp075_odBoxOk 2
      ⟨11479, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp075_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1249, 1251, 256, 44, 15, 1, false⟩, ⟨1251, 1255, 256, 44, 13, 1, false⟩,
   ⟨1255, 1263, 256, 44, 13, 1, false⟩, ⟨1263, 1271, 256, 44, 11, 1, false⟩,
   ⟨1271, 1279, 256, 44, 11, 1, false⟩, ⟨1279, 1287, 256, 44, 11, 1, false⟩,
   ⟨1287, 1303, 256, 43, 12, 1, false⟩, ⟨1303, 1319, 256, 43, 11, 1, false⟩,
   ⟨1319, 1335, 256, 43, 10, 1, false⟩, ⟨1335, 1351, 256, 43, 10, 1, false⟩,
   ⟨1351, 1367, 256, 43, 9, 1, false⟩, ⟨1367, 1383, 256, 43, 9, 1, false⟩,
   ⟨1383, 1399, 256, 43, 9, 1, false⟩, ⟨1399, 1415, 256, 43, 9, 1, false⟩,
   ⟨1415, 1431, 256, 43, 9, 1, false⟩, ⟨1431, 1463, 256, 43, 11, 1, false⟩,
   ⟨1463, 1495, 256, 43, 10, 1, false⟩, ⟨1495, 1527, 256, 43, 9, 1, false⟩,
   ⟨1527, 1559, 256, 43, 9, 1, false⟩, ⟨1559, 1591, 256, 42, 9, 1, false⟩,
   ⟨1591, 1623, 256, 42, 8, 1, false⟩, ⟨1623, 1655, 256, 42, 8, 1, false⟩,
   ⟨1655, 1687, 256, 42, 8, 1, false⟩, ⟨1687, 1719, 256, 42, 8, 1, false⟩,
   ⟨1719, 1751, 256, 42, 7, 1, false⟩, ⟨1751, 1783, 256, 42, 7, 1, false⟩,
   ⟨1783, 1815, 256, 42, 7, 1, false⟩, ⟨1815, 1847, 256, 41, 7, 1, false⟩,
   ⟨1847, 1879, 256, 41, 7, 1, false⟩, ⟨1879, 1911, 256, 41, 7, 1, false⟩,
   ⟨1911, 1943, 256, 41, 7, 1, false⟩, ⟨1943, 1975, 256, 41, 7, 1, false⟩,
   ⟨1975, 2007, 256, 41, 7, 1, false⟩, ⟨2007, 2039, 256, 41, 7, 1, false⟩,
   ⟨2039, 2071, 256, 41, 7, 1, false⟩, ⟨2071, 2103, 256, 40, 7, 1, false⟩,
   ⟨2103, 2135, 256, 40, 7, 1, false⟩, ⟨2135, 2167, 256, 40, 7, 1, false⟩,
   ⟨2167, 2199, 256, 40, 7, 1, false⟩, ⟨2199, 2231, 256, 40, 7, 1, false⟩,
   ⟨2231, 2263, 256, 40, 6, 1, false⟩, ⟨2263, 2327, 256, 40, 10, 1, false⟩,
   ⟨2327, 2391, 256, 39, 9, 1, false⟩, ⟨2391, 2455, 256, 39, 8, 1, false⟩,
   ⟨2455, 2519, 256, 39, 8, 1, false⟩, ⟨2519, 2583, 256, 39, 7, 1, false⟩,
   ⟨2583, 2647, 256, 38, 7, 1, false⟩, ⟨2647, 2711, 256, 38, 7, 1, false⟩,
   ⟨2711, 2775, 256, 38, 7, 1, false⟩, ⟨2775, 2839, 256, 38, 6, 1, false⟩,
   ⟨2839, 2903, 256, 37, 6, 1, false⟩, ⟨2903, 2967, 256, 37, 6, 1, false⟩,
   ⟨2967, 3031, 256, 37, 6, 1, false⟩, ⟨3031, 3095, 256, 37, 5, 1, false⟩,
   ⟨3095, 3159, 256, 36, 5, 1, false⟩, ⟨3159, 3223, 256, 36, 5, 1, false⟩,
   ⟨3223, 3287, 256, 36, 5, 1, false⟩, ⟨3287, 3415, 256, 36, 8, 1, false⟩,
   ⟨3415, 3543, 256, 35, 6, 1, false⟩, ⟨3543, 3671, 256, 35, 6, 1, false⟩]
def pcp075_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨3671, 3799, 256, 34, 5, 1, false⟩, ⟨3799, 3927, 256, 34, 5, 1, false⟩,
   ⟨3927, 4055, 256, 33, 5, 1, false⟩, ⟨4055, 4183, 256, 33, 5, 1, false⟩,
   ⟨4183, 4311, 256, 32, 5, 1, false⟩, ⟨4311, 4439, 256, 32, 4, 1, false⟩,
   ⟨4439, 4567, 256, 31, 4, 1, false⟩, ⟨4567, 4823, 256, 31, 6, 1, false⟩,
   ⟨4823, 5079, 256, 30, 6, 1, false⟩, ⟨5079, 5335, 256, 29, 5, 1, false⟩,
   ⟨5335, 5591, 256, 28, 6, 0, false⟩, ⟨5591, 5847, 256, 27, 5, 0, false⟩,
   ⟨5847, 6103, 256, 26, 5, 0, false⟩, ⟨6103, 6359, 256, 25, 4, 0, false⟩,
   ⟨6359, 6615, 256, 24, 4, 0, false⟩, ⟨6615, 6871, 256, 23, 4, 0, false⟩,
   ⟨6871, 7383, 256, 22, 6, 1, false⟩, ⟨7383, 7895, 256, 20, 6, 0, false⟩,
   ⟨7895, 8407, 256, 18, 5, 0, false⟩, ⟨8407, 8919, 256, 16, 5, 0, false⟩,
   ⟨8919, 9431, 256, 14, 5, 0, false⟩, ⟨9431, 9943, 256, 12, 4, 0, false⟩,
   ⟨9943, 10455, 256, 10, 4, 0, false⟩, ⟨10455, 10967, 256, 8, 4, 0, false⟩,
   ⟨10967, 11479, 256, 6, 4, 0, false⟩, ⟨11479, 12288, 256, 4, 4, 0, false⟩]
def pcp075_od2_s1_boxes : List OddFastBox :=
  pcp075_od2_s1_boxes_c0 ++ pcp075_od2_s1_boxes_c1
private theorem pcp075_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 2 48 1 12288 256
      3671 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 2 48 1 12288 256
      1249 256 (pcp075_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_59 <|
  hr
private theorem pcp075_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 2 48 1 12288 256
      3671 256 pcp075_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od2_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp075_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 2 48 1 12288 256
      1249 256 pcp075_od2_s1_boxes = true :=
  pcp075_od2_s1_ok_s0 <|
  pcp075_od2_s1_ok_last

theorem pcp075_od2_s1 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 2
        1249 256 12288 256) :=
  pcp075_oddSeg 2 1249 256 (by decide) 12288 256 (by decide)
    pcp075_od2_s1_boxes rfl pcp075_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
