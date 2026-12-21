/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_od6_s0_0 :
    pcp072_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 5, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_1 :
    pcp072_odBoxOk 6
      ⟨113, 114, 16, 41, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_2 :
    pcp072_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_3 :
    pcp072_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_4 :
    pcp072_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_5 :
    pcp072_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_6 :
    pcp072_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_7 :
    pcp072_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_8 :
    pcp072_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_9 :
    pcp072_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_10 :
    pcp072_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_11 :
    pcp072_odBoxOk 6
      ⟨474, 475, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_12 :
    pcp072_odBoxOk 6
      ⟨475, 476, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_13 :
    pcp072_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_14 :
    pcp072_odBoxOk 6
      ⟨477, 478, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_15 :
    pcp072_odBoxOk 6
      ⟨478, 479, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_16 :
    pcp072_odBoxOk 6
      ⟨479, 480, 64, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_17 :
    pcp072_odBoxOk 6
      ⟨1920, 1921, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_18 :
    pcp072_odBoxOk 6
      ⟨1921, 1922, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_19 :
    pcp072_odBoxOk 6
      ⟨3844, 3845, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s0_20 :
    pcp072_odBoxOk 6
      ⟨3845, 3846, 512, 47, 16, 2, false⟩ = true := by
  decide +kernel
def pcp072_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 5, true⟩, ⟨113, 114, 16, 41, 17, 1, true⟩,
   ⟨228, 229, 32, 41, 10, 1, true⟩, ⟨229, 230, 32, 41, 10, 1, true⟩,
   ⟨230, 231, 32, 41, 10, 1, true⟩, ⟨231, 232, 32, 41, 10, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 11, 1, true⟩, ⟨235, 236, 32, 41, 11, 1, true⟩,
   ⟨236, 237, 32, 41, 12, 1, true⟩, ⟨474, 475, 64, 41, 11, 1, true⟩,
   ⟨475, 476, 64, 41, 11, 1, true⟩, ⟨476, 477, 64, 41, 11, 1, true⟩,
   ⟨477, 478, 64, 41, 12, 1, true⟩, ⟨478, 479, 64, 41, 13, 1, true⟩,
   ⟨479, 480, 64, 41, 15, 4, true⟩, ⟨1920, 1921, 256, 47, 13, 1, false⟩,
   ⟨1921, 1922, 256, 47, 14, 1, false⟩, ⟨3844, 3845, 512, 47, 14, 1, false⟩,
   ⟨3845, 3846, 512, 47, 16, 2, false⟩]
theorem pcp072_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 3846 512 112 16 pcp072_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od6_s0 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 6
        112 16 3846 512) :=
  pcp072_oddSeg 6 112 16 (by decide) 3846 512 (by decide)
    pcp072_od6_s0_boxes rfl pcp072_od6_s0_ok

theorem pcp072_od6_s1_0 :
    pcp072_odBoxOk 6
      ⟨1963, 1964, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_1 :
    pcp072_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_2 :
    pcp072_odBoxOk 6
      ⟨983, 985, 128, 41, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_3 :
    pcp072_odBoxOk 6
      ⟨985, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_4 :
    pcp072_odBoxOk 6
      ⟨987, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_5 :
    pcp072_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_6 :
    pcp072_odBoxOk 6
      ⟨991, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_7 :
    pcp072_odBoxOk 6
      ⟨993, 997, 128, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_8 :
    pcp072_odBoxOk 6
      ⟨997, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_9 :
    pcp072_odBoxOk 6
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_10 :
    pcp072_odBoxOk 6
      ⟨1005, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_11 :
    pcp072_odBoxOk 6
      ⟨1009, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_12 :
    pcp072_odBoxOk 6
      ⟨1013, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_13 :
    pcp072_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_14 :
    pcp072_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_15 :
    pcp072_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_16 :
    pcp072_odBoxOk 6
      ⟨1029, 1037, 128, 40, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_17 :
    pcp072_odBoxOk 6
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_18 :
    pcp072_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_19 :
    pcp072_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_20 :
    pcp072_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_21 :
    pcp072_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_22 :
    pcp072_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_23 :
    pcp072_odBoxOk 6
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_24 :
    pcp072_odBoxOk 6
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_25 :
    pcp072_odBoxOk 6
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_26 :
    pcp072_odBoxOk 6
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_27 :
    pcp072_odBoxOk 6
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_28 :
    pcp072_odBoxOk 6
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_29 :
    pcp072_odBoxOk 6
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_30 :
    pcp072_odBoxOk 6
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_31 :
    pcp072_odBoxOk 6
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_32 :
    pcp072_odBoxOk 6
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_33 :
    pcp072_odBoxOk 6
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_34 :
    pcp072_odBoxOk 6
      ⟨1173, 1189, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_35 :
    pcp072_odBoxOk 6
      ⟨1189, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_36 :
    pcp072_odBoxOk 6
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_37 :
    pcp072_odBoxOk 6
      ⟨1221, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_38 :
    pcp072_odBoxOk 6
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_39 :
    pcp072_odBoxOk 6
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_40 :
    pcp072_odBoxOk 6
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_41 :
    pcp072_odBoxOk 6
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_42 :
    pcp072_odBoxOk 6
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_43 :
    pcp072_odBoxOk 6
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_44 :
    pcp072_odBoxOk 6
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_45 :
    pcp072_odBoxOk 6
      ⟨1349, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_46 :
    pcp072_odBoxOk 6
      ⟨1365, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_47 :
    pcp072_odBoxOk 6
      ⟨1381, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_48 :
    pcp072_odBoxOk 6
      ⟨1397, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_49 :
    pcp072_odBoxOk 6
      ⟨1413, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_50 :
    pcp072_odBoxOk 6
      ⟨1429, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_51 :
    pcp072_odBoxOk 6
      ⟨1445, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_52 :
    pcp072_odBoxOk 6
      ⟨1461, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_53 :
    pcp072_odBoxOk 6
      ⟨1477, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_54 :
    pcp072_odBoxOk 6
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_55 :
    pcp072_odBoxOk 6
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_56 :
    pcp072_odBoxOk 6
      ⟨1525, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_57 :
    pcp072_odBoxOk 6
      ⟨1541, 1557, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_58 :
    pcp072_odBoxOk 6
      ⟨1557, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_59 :
    pcp072_odBoxOk 6
      ⟨1573, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_60 :
    pcp072_odBoxOk 6
      ⟨1589, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_61 :
    pcp072_odBoxOk 6
      ⟨1605, 1621, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_62 :
    pcp072_odBoxOk 6
      ⟨1621, 1637, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_63 :
    pcp072_odBoxOk 6
      ⟨1637, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_64 :
    pcp072_odBoxOk 6
      ⟨1653, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_65 :
    pcp072_odBoxOk 6
      ⟨1669, 1685, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_66 :
    pcp072_odBoxOk 6
      ⟨1685, 1701, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_67 :
    pcp072_odBoxOk 6
      ⟨1701, 1717, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_68 :
    pcp072_odBoxOk 6
      ⟨1717, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_69 :
    pcp072_odBoxOk 6
      ⟨1733, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_70 :
    pcp072_odBoxOk 6
      ⟨1749, 1781, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_71 :
    pcp072_odBoxOk 6
      ⟨1781, 1813, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_72 :
    pcp072_odBoxOk 6
      ⟨1813, 1845, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_73 :
    pcp072_odBoxOk 6
      ⟨1845, 1877, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_74 :
    pcp072_odBoxOk 6
      ⟨1877, 1909, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_75 :
    pcp072_odBoxOk 6
      ⟨1909, 1941, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_76 :
    pcp072_odBoxOk 6
      ⟨1941, 1973, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_77 :
    pcp072_odBoxOk 6
      ⟨1973, 2005, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_78 :
    pcp072_odBoxOk 6
      ⟨2005, 2037, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_79 :
    pcp072_odBoxOk 6
      ⟨2037, 2069, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_80 :
    pcp072_odBoxOk 6
      ⟨2069, 2101, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_81 :
    pcp072_odBoxOk 6
      ⟨2101, 2133, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_82 :
    pcp072_odBoxOk 6
      ⟨2133, 2165, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_83 :
    pcp072_odBoxOk 6
      ⟨2165, 2197, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_84 :
    pcp072_odBoxOk 6
      ⟨2197, 2229, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_85 :
    pcp072_odBoxOk 6
      ⟨2229, 2261, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_86 :
    pcp072_odBoxOk 6
      ⟨2261, 2293, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_87 :
    pcp072_odBoxOk 6
      ⟨2293, 2357, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_88 :
    pcp072_odBoxOk 6
      ⟨2357, 2421, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_89 :
    pcp072_odBoxOk 6
      ⟨2421, 2485, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_90 :
    pcp072_odBoxOk 6
      ⟨2485, 2549, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_91 :
    pcp072_odBoxOk 6
      ⟨2549, 2613, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_92 :
    pcp072_odBoxOk 6
      ⟨2613, 2677, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_93 :
    pcp072_odBoxOk 6
      ⟨2677, 2741, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_94 :
    pcp072_odBoxOk 6
      ⟨2741, 2805, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_95 :
    pcp072_odBoxOk 6
      ⟨2805, 2869, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_96 :
    pcp072_odBoxOk 6
      ⟨2869, 2933, 128, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_97 :
    pcp072_odBoxOk 6
      ⟨2933, 2997, 128, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_98 :
    pcp072_odBoxOk 6
      ⟨2997, 3061, 128, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_99 :
    pcp072_odBoxOk 6
      ⟨3061, 3125, 128, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_100 :
    pcp072_odBoxOk 6
      ⟨3125, 3189, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_101 :
    pcp072_odBoxOk 6
      ⟨3189, 3253, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_102 :
    pcp072_odBoxOk 6
      ⟨3253, 3381, 128, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_103 :
    pcp072_odBoxOk 6
      ⟨3381, 3509, 128, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_104 :
    pcp072_odBoxOk 6
      ⟨3509, 3637, 128, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_105 :
    pcp072_odBoxOk 6
      ⟨3637, 3765, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_106 :
    pcp072_odBoxOk 6
      ⟨3765, 3893, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_107 :
    pcp072_odBoxOk 6
      ⟨3893, 4021, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_108 :
    pcp072_odBoxOk 6
      ⟨4021, 4149, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_109 :
    pcp072_odBoxOk 6
      ⟨4149, 4277, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_110 :
    pcp072_odBoxOk 6
      ⟨4277, 4405, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_111 :
    pcp072_odBoxOk 6
      ⟨4405, 4533, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_112 :
    pcp072_odBoxOk 6
      ⟨4533, 4661, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_113 :
    pcp072_odBoxOk 6
      ⟨4661, 4789, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_114 :
    pcp072_odBoxOk 6
      ⟨4789, 4917, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_115 :
    pcp072_odBoxOk 6
      ⟨4917, 5045, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_116 :
    pcp072_odBoxOk 6
      ⟨5045, 5301, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_117 :
    pcp072_odBoxOk 6
      ⟨5301, 5557, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_118 :
    pcp072_odBoxOk 6
      ⟨5557, 5813, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_119 :
    pcp072_odBoxOk 6
      ⟨11626, 11957, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od6_s1_120 :
    pcp072_odBoxOk 6
      ⟨11957, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp072_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨1963, 1964, 256, 47, 13, 1, false⟩, ⟨982, 983, 128, 41, 13, 1, false⟩,
   ⟨983, 985, 128, 41, 15, 2, false⟩, ⟨985, 987, 128, 41, 13, 1, false⟩,
   ⟨987, 989, 128, 41, 12, 1, false⟩, ⟨989, 991, 128, 41, 11, 1, false⟩,
   ⟨991, 993, 128, 41, 11, 1, false⟩, ⟨993, 997, 128, 41, 14, 2, false⟩,
   ⟨997, 1001, 128, 41, 11, 1, false⟩, ⟨1001, 1005, 128, 41, 11, 1, false⟩,
   ⟨1005, 1009, 128, 41, 10, 1, false⟩, ⟨1009, 1013, 128, 41, 10, 1, false⟩,
   ⟨1013, 1017, 128, 41, 9, 1, false⟩, ⟨1017, 1021, 128, 41, 9, 1, false⟩,
   ⟨1021, 1025, 128, 41, 9, 1, false⟩, ⟨1025, 1029, 128, 40, 9, 1, false⟩,
   ⟨1029, 1037, 128, 40, 13, 2, false⟩, ⟨1037, 1045, 128, 40, 10, 1, false⟩,
   ⟨1045, 1053, 128, 40, 9, 1, false⟩, ⟨1053, 1061, 128, 40, 9, 1, false⟩,
   ⟨1061, 1069, 128, 40, 9, 1, false⟩, ⟨1069, 1077, 128, 40, 9, 1, false⟩,
   ⟨1077, 1085, 128, 40, 8, 1, false⟩, ⟨1085, 1093, 128, 40, 8, 1, false⟩,
   ⟨1093, 1101, 128, 40, 7, 1, false⟩, ⟨1101, 1109, 128, 40, 7, 1, false⟩,
   ⟨1109, 1117, 128, 40, 7, 1, false⟩, ⟨1117, 1125, 128, 40, 7, 1, false⟩,
   ⟨1125, 1133, 128, 40, 7, 1, false⟩, ⟨1133, 1141, 128, 40, 7, 1, false⟩,
   ⟨1141, 1149, 128, 40, 7, 1, false⟩, ⟨1149, 1157, 128, 40, 7, 1, false⟩,
   ⟨1157, 1165, 128, 39, 7, 1, false⟩, ⟨1165, 1173, 128, 39, 7, 1, false⟩,
   ⟨1173, 1189, 128, 39, 10, 1, false⟩, ⟨1189, 1205, 128, 39, 9, 1, false⟩,
   ⟨1205, 1221, 128, 39, 8, 1, false⟩, ⟨1221, 1237, 128, 39, 8, 1, false⟩,
   ⟨1237, 1253, 128, 39, 7, 1, false⟩, ⟨1253, 1269, 128, 39, 7, 1, false⟩,
   ⟨1269, 1285, 128, 39, 7, 1, false⟩, ⟨1285, 1301, 128, 38, 7, 1, false⟩,
   ⟨1301, 1317, 128, 38, 7, 1, false⟩, ⟨1317, 1333, 128, 38, 7, 1, false⟩,
   ⟨1333, 1349, 128, 38, 7, 1, false⟩, ⟨1349, 1365, 128, 38, 7, 1, false⟩,
   ⟨1365, 1381, 128, 38, 7, 1, false⟩, ⟨1381, 1397, 128, 38, 7, 1, false⟩,
   ⟨1397, 1413, 128, 38, 7, 1, false⟩, ⟨1413, 1429, 128, 37, 7, 1, false⟩,
   ⟨1429, 1445, 128, 37, 7, 1, false⟩, ⟨1445, 1461, 128, 37, 7, 1, false⟩,
   ⟨1461, 1477, 128, 37, 7, 1, false⟩, ⟨1477, 1493, 128, 37, 7, 1, false⟩,
   ⟨1493, 1509, 128, 37, 7, 1, false⟩, ⟨1509, 1525, 128, 37, 7, 1, false⟩,
   ⟨1525, 1541, 128, 37, 6, 1, false⟩, ⟨1541, 1557, 128, 36, 6, 1, false⟩,
   ⟨1557, 1573, 128, 36, 6, 1, false⟩, ⟨1573, 1589, 128, 36, 6, 1, false⟩]
def pcp072_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨1589, 1605, 128, 36, 6, 1, false⟩, ⟨1605, 1621, 128, 36, 6, 1, false⟩,
   ⟨1621, 1637, 128, 36, 5, 1, false⟩, ⟨1637, 1653, 128, 36, 5, 1, false⟩,
   ⟨1653, 1669, 128, 36, 5, 1, false⟩, ⟨1669, 1685, 128, 35, 5, 1, false⟩,
   ⟨1685, 1701, 128, 35, 5, 1, false⟩, ⟨1701, 1717, 128, 35, 5, 1, false⟩,
   ⟨1717, 1733, 128, 35, 5, 1, false⟩, ⟨1733, 1749, 128, 35, 5, 1, false⟩,
   ⟨1749, 1781, 128, 35, 9, 1, false⟩, ⟨1781, 1813, 128, 35, 7, 1, false⟩,
   ⟨1813, 1845, 128, 34, 7, 1, false⟩, ⟨1845, 1877, 128, 34, 7, 1, false⟩,
   ⟨1877, 1909, 128, 34, 6, 1, false⟩, ⟨1909, 1941, 128, 34, 6, 1, false⟩,
   ⟨1941, 1973, 128, 33, 5, 1, false⟩, ⟨1973, 2005, 128, 33, 5, 1, false⟩,
   ⟨2005, 2037, 128, 33, 5, 1, false⟩, ⟨2037, 2069, 128, 33, 5, 1, false⟩,
   ⟨2069, 2101, 128, 32, 5, 1, false⟩, ⟨2101, 2133, 128, 32, 5, 1, false⟩,
   ⟨2133, 2165, 128, 32, 5, 1, false⟩, ⟨2165, 2197, 128, 32, 5, 1, false⟩,
   ⟨2197, 2229, 128, 31, 5, 1, false⟩, ⟨2229, 2261, 128, 31, 5, 1, false⟩,
   ⟨2261, 2293, 128, 31, 5, 1, false⟩, ⟨2293, 2357, 128, 31, 7, 1, false⟩,
   ⟨2357, 2421, 128, 30, 6, 1, false⟩, ⟨2421, 2485, 128, 30, 5, 1, false⟩,
   ⟨2485, 2549, 128, 29, 5, 1, false⟩, ⟨2549, 2613, 128, 29, 5, 1, false⟩,
   ⟨2613, 2677, 128, 28, 5, 1, false⟩, ⟨2677, 2741, 128, 28, 5, 1, false⟩,
   ⟨2741, 2805, 128, 27, 5, 1, false⟩, ⟨2805, 2869, 128, 27, 5, 1, false⟩,
   ⟨2869, 2933, 128, 26, 5, 1, false⟩, ⟨2933, 2997, 128, 26, 5, 1, false⟩,
   ⟨2997, 3061, 128, 25, 4, 1, false⟩, ⟨3061, 3125, 128, 25, 4, 1, false⟩,
   ⟨3125, 3189, 128, 24, 7, 0, false⟩, ⟨3189, 3253, 128, 24, 5, 0, false⟩,
   ⟨3253, 3381, 128, 23, 6, 1, false⟩, ⟨3381, 3509, 128, 22, 5, 1, false⟩,
   ⟨3509, 3637, 128, 21, 5, 1, false⟩, ⟨3637, 3765, 128, 20, 7, 0, false⟩,
   ⟨3765, 3893, 128, 19, 5, 0, false⟩, ⟨3893, 4021, 128, 18, 5, 0, false⟩,
   ⟨4021, 4149, 128, 17, 5, 0, false⟩, ⟨4149, 4277, 128, 16, 5, 0, false⟩,
   ⟨4277, 4405, 128, 15, 5, 0, false⟩, ⟨4405, 4533, 128, 14, 4, 0, false⟩,
   ⟨4533, 4661, 128, 13, 4, 0, false⟩, ⟨4661, 4789, 128, 12, 4, 0, false⟩,
   ⟨4789, 4917, 128, 11, 4, 0, false⟩, ⟨4917, 5045, 128, 10, 4, 0, false⟩,
   ⟨5045, 5301, 128, 9, 6, 1, false⟩, ⟨5301, 5557, 128, 7, 6, 0, false⟩,
   ⟨5557, 5813, 128, 5, 5, 0, false⟩, ⟨11626, 11957, 256, 3, 3, 0, false⟩]
def pcp072_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨11957, 12288, 256, 2, 2, 0, false⟩]
def pcp072_od6_s1_boxes : List OddFastBox :=
  pcp072_od6_s1_boxes_c0 ++ pcp072_od6_s1_boxes_c1 ++ pcp072_od6_s1_boxes_c2
private theorem pcp072_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      1589 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      1963 256 (pcp072_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_59 <|
  hr
private theorem pcp072_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      11957 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      1589 128 (pcp072_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_119 <|
  hr
private theorem pcp072_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      11957 256 pcp072_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od6_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp072_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 6 48 1 12288 256
      1963 256 pcp072_od6_s1_boxes = true :=
  pcp072_od6_s1_ok_s0 <|
  pcp072_od6_s1_ok_s1 <|
  pcp072_od6_s1_ok_last

theorem pcp072_od6_s1 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 6
        1963 256 12288 256) :=
  pcp072_oddSeg 6 1963 256 (by decide) 12288 256 (by decide)
    pcp072_od6_s1_boxes rfl pcp072_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
