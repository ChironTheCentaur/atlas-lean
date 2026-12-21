/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od6_s0_0 :
    pcp047_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_1 :
    pcp047_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_2 :
    pcp047_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_3 :
    pcp047_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_4 :
    pcp047_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_5 :
    pcp047_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_6 :
    pcp047_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_7 :
    pcp047_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_8 :
    pcp047_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_9 :
    pcp047_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_10 :
    pcp047_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_11 :
    pcp047_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_12 :
    pcp047_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_13 :
    pcp047_odBoxOk 6
      ⟨245, 246, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_14 :
    pcp047_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_15 :
    pcp047_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_16 :
    pcp047_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_17 :
    pcp047_odBoxOk 6
      ⟨495, 496, 64, 41, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_18 :
    pcp047_odBoxOk 6
      ⟨992, 993, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_19 :
    pcp047_odBoxOk 6
      ⟨1986, 1987, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_20 :
    pcp047_odBoxOk 6
      ⟨1987, 1988, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_21 :
    pcp047_odBoxOk 6
      ⟨7952, 7953, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s0_22 :
    pcp047_odBoxOk 6
      ⟨7953, 7954, 1024, 47, 18, 2, false⟩ = true := by
  decide +kernel
def pcp047_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 8, 1, true⟩, ⟨114, 115, 16, 41, 8, 1, true⟩,
   ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩, ⟨117, 118, 16, 41, 9, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 10, 1, true⟩,
   ⟨240, 241, 32, 41, 9, 1, false⟩, ⟨241, 242, 32, 41, 10, 1, false⟩,
   ⟨242, 243, 32, 41, 10, 1, false⟩, ⟨243, 244, 32, 41, 10, 1, false⟩,
   ⟨244, 245, 32, 41, 11, 1, false⟩, ⟨245, 246, 32, 41, 13, 1, false⟩,
   ⟨492, 493, 64, 41, 11, 1, false⟩, ⟨493, 494, 64, 41, 11, 1, false⟩,
   ⟨494, 495, 64, 41, 12, 1, false⟩, ⟨495, 496, 64, 41, 17, 1, false⟩,
   ⟨992, 993, 128, 41, 13, 1, false⟩, ⟨1986, 1987, 256, 47, 13, 1, false⟩,
   ⟨1987, 1988, 256, 47, 14, 1, false⟩, ⟨7952, 7953, 1024, 47, 15, 1, false⟩,
   ⟨7953, 7954, 1024, 47, 18, 2, false⟩]
theorem pcp047_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 7954 1024 112 16 pcp047_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od6_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 6
        112 16 7954 1024) :=
  pcp047_oddSeg 6 112 16 (by decide) 7954 1024 (by decide)
    pcp047_od6_s0_boxes rfl pcp047_od6_s0_ok

theorem pcp047_od6_s1_0 :
    pcp047_odBoxOk 6
      ⟨4001, 4002, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_1 :
    pcp047_odBoxOk 6
      ⟨2001, 2002, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_2 :
    pcp047_odBoxOk 6
      ⟨1001, 1002, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_3 :
    pcp047_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_4 :
    pcp047_odBoxOk 6
      ⟨1003, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_5 :
    pcp047_odBoxOk 6
      ⟨1005, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_6 :
    pcp047_odBoxOk 6
      ⟨1007, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_7 :
    pcp047_odBoxOk 6
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_8 :
    pcp047_odBoxOk 6
      ⟨1011, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_9 :
    pcp047_odBoxOk 6
      ⟨1015, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_10 :
    pcp047_odBoxOk 6
      ⟨1019, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_11 :
    pcp047_odBoxOk 6
      ⟨1023, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_12 :
    pcp047_odBoxOk 6
      ⟨1027, 1031, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_13 :
    pcp047_odBoxOk 6
      ⟨1031, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_14 :
    pcp047_odBoxOk 6
      ⟨1035, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_15 :
    pcp047_odBoxOk 6
      ⟨1043, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_16 :
    pcp047_odBoxOk 6
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_17 :
    pcp047_odBoxOk 6
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_18 :
    pcp047_odBoxOk 6
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_19 :
    pcp047_odBoxOk 6
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_20 :
    pcp047_odBoxOk 6
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_21 :
    pcp047_odBoxOk 6
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_22 :
    pcp047_odBoxOk 6
      ⟨1099, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_23 :
    pcp047_odBoxOk 6
      ⟨1107, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_24 :
    pcp047_odBoxOk 6
      ⟨1115, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_25 :
    pcp047_odBoxOk 6
      ⟨1123, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_26 :
    pcp047_odBoxOk 6
      ⟨1131, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_27 :
    pcp047_odBoxOk 6
      ⟨1147, 1163, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_28 :
    pcp047_odBoxOk 6
      ⟨1163, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_29 :
    pcp047_odBoxOk 6
      ⟨1179, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_30 :
    pcp047_odBoxOk 6
      ⟨1195, 1211, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_31 :
    pcp047_odBoxOk 6
      ⟨1211, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_32 :
    pcp047_odBoxOk 6
      ⟨1227, 1243, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_33 :
    pcp047_odBoxOk 6
      ⟨1243, 1259, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_34 :
    pcp047_odBoxOk 6
      ⟨1259, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_35 :
    pcp047_odBoxOk 6
      ⟨1275, 1291, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_36 :
    pcp047_odBoxOk 6
      ⟨1291, 1307, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_37 :
    pcp047_odBoxOk 6
      ⟨1307, 1323, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_38 :
    pcp047_odBoxOk 6
      ⟨1323, 1339, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_39 :
    pcp047_odBoxOk 6
      ⟨1339, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_40 :
    pcp047_odBoxOk 6
      ⟨1355, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_41 :
    pcp047_odBoxOk 6
      ⟨1371, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_42 :
    pcp047_odBoxOk 6
      ⟨1387, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_43 :
    pcp047_odBoxOk 6
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_44 :
    pcp047_odBoxOk 6
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_45 :
    pcp047_odBoxOk 6
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_46 :
    pcp047_odBoxOk 6
      ⟨1419, 1427, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_47 :
    pcp047_odBoxOk 6
      ⟨1427, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_48 :
    pcp047_odBoxOk 6
      ⟨1435, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_49 :
    pcp047_odBoxOk 6
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_50 :
    pcp047_odBoxOk 6
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_51 :
    pcp047_odBoxOk 6
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_52 :
    pcp047_odBoxOk 6
      ⟨1467, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_53 :
    pcp047_odBoxOk 6
      ⟨1475, 1483, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_54 :
    pcp047_odBoxOk 6
      ⟨1483, 1491, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_55 :
    pcp047_odBoxOk 6
      ⟨1491, 1499, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_56 :
    pcp047_odBoxOk 6
      ⟨1499, 1507, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_57 :
    pcp047_odBoxOk 6
      ⟨1507, 1515, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_58 :
    pcp047_odBoxOk 6
      ⟨1515, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_59 :
    pcp047_odBoxOk 6
      ⟨1523, 1531, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_60 :
    pcp047_odBoxOk 6
      ⟨1531, 1539, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_61 :
    pcp047_odBoxOk 6
      ⟨1539, 1547, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_62 :
    pcp047_odBoxOk 6
      ⟨1547, 1555, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_63 :
    pcp047_odBoxOk 6
      ⟨1555, 1563, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_64 :
    pcp047_odBoxOk 6
      ⟨1563, 1571, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_65 :
    pcp047_odBoxOk 6
      ⟨1571, 1579, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_66 :
    pcp047_odBoxOk 6
      ⟨1579, 1587, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_67 :
    pcp047_odBoxOk 6
      ⟨1587, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_68 :
    pcp047_odBoxOk 6
      ⟨1595, 1603, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_69 :
    pcp047_odBoxOk 6
      ⟨1603, 1611, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_70 :
    pcp047_odBoxOk 6
      ⟨1611, 1619, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_71 :
    pcp047_odBoxOk 6
      ⟨1619, 1627, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_72 :
    pcp047_odBoxOk 6
      ⟨1627, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_73 :
    pcp047_odBoxOk 6
      ⟨1635, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_74 :
    pcp047_odBoxOk 6
      ⟨1643, 1651, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_75 :
    pcp047_odBoxOk 6
      ⟨1651, 1667, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_76 :
    pcp047_odBoxOk 6
      ⟨1667, 1683, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_77 :
    pcp047_odBoxOk 6
      ⟨1683, 1699, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_78 :
    pcp047_odBoxOk 6
      ⟨1699, 1715, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_79 :
    pcp047_odBoxOk 6
      ⟨1715, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_80 :
    pcp047_odBoxOk 6
      ⟨1731, 1747, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_81 :
    pcp047_odBoxOk 6
      ⟨1747, 1763, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_82 :
    pcp047_odBoxOk 6
      ⟨1763, 1779, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_83 :
    pcp047_odBoxOk 6
      ⟨1779, 1795, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_84 :
    pcp047_odBoxOk 6
      ⟨1795, 1811, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_85 :
    pcp047_odBoxOk 6
      ⟨1811, 1827, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_86 :
    pcp047_odBoxOk 6
      ⟨1827, 1843, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_87 :
    pcp047_odBoxOk 6
      ⟨1843, 1875, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_88 :
    pcp047_odBoxOk 6
      ⟨1875, 1907, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_89 :
    pcp047_odBoxOk 6
      ⟨1907, 1939, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_90 :
    pcp047_odBoxOk 6
      ⟨1939, 1971, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_91 :
    pcp047_odBoxOk 6
      ⟨1971, 2003, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_92 :
    pcp047_odBoxOk 6
      ⟨2003, 2035, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_93 :
    pcp047_odBoxOk 6
      ⟨2035, 2067, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_94 :
    pcp047_odBoxOk 6
      ⟨2067, 2099, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_95 :
    pcp047_odBoxOk 6
      ⟨2099, 2131, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_96 :
    pcp047_odBoxOk 6
      ⟨2131, 2163, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_97 :
    pcp047_odBoxOk 6
      ⟨2163, 2195, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_98 :
    pcp047_odBoxOk 6
      ⟨2195, 2227, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_99 :
    pcp047_odBoxOk 6
      ⟨2227, 2259, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_100 :
    pcp047_odBoxOk 6
      ⟨2259, 2323, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_101 :
    pcp047_odBoxOk 6
      ⟨2323, 2387, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_102 :
    pcp047_odBoxOk 6
      ⟨2387, 2451, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_103 :
    pcp047_odBoxOk 6
      ⟨2451, 2515, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_104 :
    pcp047_odBoxOk 6
      ⟨2515, 2579, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_105 :
    pcp047_odBoxOk 6
      ⟨2579, 2643, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_106 :
    pcp047_odBoxOk 6
      ⟨2643, 2707, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_107 :
    pcp047_odBoxOk 6
      ⟨2707, 2771, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_108 :
    pcp047_odBoxOk 6
      ⟨2771, 2835, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_109 :
    pcp047_odBoxOk 6
      ⟨2835, 2899, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_110 :
    pcp047_odBoxOk 6
      ⟨2899, 2963, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_111 :
    pcp047_odBoxOk 6
      ⟨2963, 3027, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_112 :
    pcp047_odBoxOk 6
      ⟨3027, 3091, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_113 :
    pcp047_odBoxOk 6
      ⟨3091, 3155, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_114 :
    pcp047_odBoxOk 6
      ⟨3155, 3219, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_115 :
    pcp047_odBoxOk 6
      ⟨3219, 3347, 128, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_116 :
    pcp047_odBoxOk 6
      ⟨3347, 3475, 128, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_117 :
    pcp047_odBoxOk 6
      ⟨3475, 3603, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_118 :
    pcp047_odBoxOk 6
      ⟨3603, 3731, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_119 :
    pcp047_odBoxOk 6
      ⟨3731, 3859, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_120 :
    pcp047_odBoxOk 6
      ⟨3859, 3987, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_121 :
    pcp047_odBoxOk 6
      ⟨3987, 4115, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_122 :
    pcp047_odBoxOk 6
      ⟨4115, 4243, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_123 :
    pcp047_odBoxOk 6
      ⟨4243, 4371, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_124 :
    pcp047_odBoxOk 6
      ⟨4371, 4499, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_125 :
    pcp047_odBoxOk 6
      ⟨4499, 4627, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_126 :
    pcp047_odBoxOk 6
      ⟨4627, 4755, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_127 :
    pcp047_odBoxOk 6
      ⟨4755, 4883, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_128 :
    pcp047_odBoxOk 6
      ⟨4883, 5011, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_129 :
    pcp047_odBoxOk 6
      ⟨5011, 5139, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_130 :
    pcp047_odBoxOk 6
      ⟨5139, 5267, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_131 :
    pcp047_odBoxOk 6
      ⟨5267, 5523, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_132 :
    pcp047_odBoxOk 6
      ⟨5523, 5779, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_133 :
    pcp047_odBoxOk 6
      ⟨11558, 11923, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od6_s1_134 :
    pcp047_odBoxOk 6
      ⟨11923, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨4001, 4002, 512, 47, 15, 1, false⟩, ⟨2001, 2002, 256, 47, 14, 1, false⟩,
   ⟨1001, 1002, 128, 41, 13, 1, false⟩, ⟨1002, 1003, 128, 41, 12, 1, false⟩,
   ⟨1003, 1005, 128, 41, 13, 1, false⟩, ⟨1005, 1007, 128, 41, 12, 1, false⟩,
   ⟨1007, 1009, 128, 41, 11, 1, false⟩, ⟨1009, 1011, 128, 41, 11, 1, false⟩,
   ⟨1011, 1015, 128, 41, 12, 1, false⟩, ⟨1015, 1019, 128, 41, 11, 1, false⟩,
   ⟨1019, 1023, 128, 41, 10, 1, false⟩, ⟨1023, 1027, 128, 41, 9, 1, false⟩,
   ⟨1027, 1031, 128, 40, 9, 1, false⟩, ⟨1031, 1035, 128, 40, 9, 1, false⟩,
   ⟨1035, 1043, 128, 40, 11, 1, false⟩, ⟨1043, 1051, 128, 40, 10, 1, false⟩,
   ⟨1051, 1059, 128, 40, 9, 1, false⟩, ⟨1059, 1067, 128, 40, 9, 1, false⟩,
   ⟨1067, 1075, 128, 40, 8, 1, false⟩, ⟨1075, 1083, 128, 40, 8, 1, false⟩,
   ⟨1083, 1091, 128, 40, 8, 1, false⟩, ⟨1091, 1099, 128, 40, 8, 1, false⟩,
   ⟨1099, 1107, 128, 40, 7, 1, false⟩, ⟨1107, 1115, 128, 40, 7, 1, false⟩,
   ⟨1115, 1123, 128, 40, 7, 1, false⟩, ⟨1123, 1131, 128, 40, 7, 1, false⟩,
   ⟨1131, 1147, 128, 40, 11, 1, false⟩, ⟨1147, 1163, 128, 40, 9, 1, false⟩,
   ⟨1163, 1179, 128, 39, 9, 1, false⟩, ⟨1179, 1195, 128, 39, 8, 1, false⟩,
   ⟨1195, 1211, 128, 39, 8, 1, false⟩, ⟨1211, 1227, 128, 39, 8, 1, false⟩,
   ⟨1227, 1243, 128, 39, 8, 1, false⟩, ⟨1243, 1259, 128, 39, 8, 1, false⟩,
   ⟨1259, 1275, 128, 39, 8, 1, false⟩, ⟨1275, 1291, 128, 39, 8, 1, false⟩,
   ⟨1291, 1307, 128, 38, 8, 1, false⟩, ⟨1307, 1323, 128, 38, 8, 1, false⟩,
   ⟨1323, 1339, 128, 38, 8, 1, false⟩, ⟨1339, 1355, 128, 38, 8, 1, false⟩,
   ⟨1355, 1371, 128, 38, 9, 1, false⟩, ⟨1371, 1387, 128, 38, 9, 1, false⟩,
   ⟨1387, 1395, 128, 38, 7, 1, false⟩, ⟨1395, 1403, 128, 38, 7, 1, false⟩,
   ⟨1403, 1411, 128, 38, 7, 1, false⟩, ⟨1411, 1419, 128, 37, 7, 1, false⟩,
   ⟨1419, 1427, 128, 37, 7, 1, false⟩, ⟨1427, 1435, 128, 37, 7, 1, false⟩,
   ⟨1435, 1443, 128, 37, 7, 1, false⟩, ⟨1443, 1451, 128, 37, 7, 1, false⟩,
   ⟨1451, 1459, 128, 37, 7, 1, false⟩, ⟨1459, 1467, 128, 37, 7, 1, false⟩,
   ⟨1467, 1475, 128, 37, 7, 1, false⟩, ⟨1475, 1483, 128, 37, 8, 1, false⟩,
   ⟨1483, 1491, 128, 37, 8, 1, false⟩, ⟨1491, 1499, 128, 37, 8, 1, false⟩,
   ⟨1499, 1507, 128, 37, 8, 1, false⟩, ⟨1507, 1515, 128, 37, 8, 1, false⟩,
   ⟨1515, 1523, 128, 37, 8, 1, false⟩, ⟨1523, 1531, 128, 37, 9, 1, false⟩]
def pcp047_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨1531, 1539, 128, 37, 9, 1, false⟩, ⟨1539, 1547, 128, 36, 9, 1, false⟩,
   ⟨1547, 1555, 128, 36, 8, 1, false⟩, ⟨1555, 1563, 128, 36, 8, 1, false⟩,
   ⟨1563, 1571, 128, 36, 8, 1, false⟩, ⟨1571, 1579, 128, 36, 8, 1, false⟩,
   ⟨1579, 1587, 128, 36, 8, 1, false⟩, ⟨1587, 1595, 128, 36, 7, 1, false⟩,
   ⟨1595, 1603, 128, 36, 7, 1, false⟩, ⟨1603, 1611, 128, 36, 7, 1, false⟩,
   ⟨1611, 1619, 128, 36, 7, 1, false⟩, ⟨1619, 1627, 128, 36, 7, 1, false⟩,
   ⟨1627, 1635, 128, 36, 7, 1, false⟩, ⟨1635, 1643, 128, 36, 7, 1, false⟩,
   ⟨1643, 1651, 128, 36, 7, 1, false⟩, ⟨1651, 1667, 128, 36, 9, 1, false⟩,
   ⟨1667, 1683, 128, 35, 8, 1, false⟩, ⟨1683, 1699, 128, 35, 7, 1, false⟩,
   ⟨1699, 1715, 128, 35, 7, 1, false⟩, ⟨1715, 1731, 128, 35, 7, 1, false⟩,
   ⟨1731, 1747, 128, 35, 7, 1, false⟩, ⟨1747, 1763, 128, 35, 6, 1, false⟩,
   ⟨1763, 1779, 128, 35, 6, 1, false⟩, ⟨1779, 1795, 128, 35, 6, 1, false⟩,
   ⟨1795, 1811, 128, 34, 6, 1, false⟩, ⟨1811, 1827, 128, 34, 5, 1, false⟩,
   ⟨1827, 1843, 128, 34, 5, 1, false⟩, ⟨1843, 1875, 128, 34, 8, 1, false⟩,
   ⟨1875, 1907, 128, 34, 7, 1, false⟩, ⟨1907, 1939, 128, 34, 6, 1, false⟩,
   ⟨1939, 1971, 128, 33, 6, 1, false⟩, ⟨1971, 2003, 128, 33, 6, 1, false⟩,
   ⟨2003, 2035, 128, 33, 5, 1, false⟩, ⟨2035, 2067, 128, 33, 5, 1, false⟩,
   ⟨2067, 2099, 128, 32, 5, 1, false⟩, ⟨2099, 2131, 128, 32, 5, 1, false⟩,
   ⟨2131, 2163, 128, 32, 5, 1, false⟩, ⟨2163, 2195, 128, 32, 5, 1, false⟩,
   ⟨2195, 2227, 128, 31, 5, 1, false⟩, ⟨2227, 2259, 128, 31, 5, 1, false⟩,
   ⟨2259, 2323, 128, 31, 8, 1, false⟩, ⟨2323, 2387, 128, 30, 6, 1, false⟩,
   ⟨2387, 2451, 128, 30, 6, 1, false⟩, ⟨2451, 2515, 128, 29, 5, 1, false⟩,
   ⟨2515, 2579, 128, 29, 5, 1, false⟩, ⟨2579, 2643, 128, 28, 5, 1, false⟩,
   ⟨2643, 2707, 128, 28, 5, 1, false⟩, ⟨2707, 2771, 128, 27, 6, 0, false⟩,
   ⟨2771, 2835, 128, 27, 5, 0, false⟩, ⟨2835, 2899, 128, 26, 5, 0, false⟩,
   ⟨2899, 2963, 128, 26, 5, 0, false⟩, ⟨2963, 3027, 128, 25, 5, 0, false⟩,
   ⟨3027, 3091, 128, 25, 5, 0, false⟩, ⟨3091, 3155, 128, 24, 5, 0, false⟩,
   ⟨3155, 3219, 128, 24, 4, 0, false⟩, ⟨3219, 3347, 128, 23, 7, 1, false⟩,
   ⟨3347, 3475, 128, 22, 6, 1, false⟩, ⟨3475, 3603, 128, 21, 6, 0, false⟩,
   ⟨3603, 3731, 128, 20, 5, 0, false⟩, ⟨3731, 3859, 128, 19, 5, 0, false⟩]
def pcp047_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨3859, 3987, 128, 18, 5, 0, false⟩, ⟨3987, 4115, 128, 17, 5, 0, false⟩,
   ⟨4115, 4243, 128, 16, 5, 0, false⟩, ⟨4243, 4371, 128, 15, 5, 0, false⟩,
   ⟨4371, 4499, 128, 14, 4, 0, false⟩, ⟨4499, 4627, 128, 13, 4, 0, false⟩,
   ⟨4627, 4755, 128, 12, 4, 0, false⟩, ⟨4755, 4883, 128, 11, 4, 0, false⟩,
   ⟨4883, 5011, 128, 10, 4, 0, false⟩, ⟨5011, 5139, 128, 9, 4, 0, false⟩,
   ⟨5139, 5267, 128, 8, 4, 0, false⟩, ⟨5267, 5523, 128, 7, 7, 0, false⟩,
   ⟨5523, 5779, 128, 5, 5, 0, false⟩, ⟨11558, 11923, 256, 3, 3, 0, false⟩,
   ⟨11923, 12288, 256, 2, 2, 0, false⟩]
def pcp047_od6_s1_boxes : List OddFastBox :=
  pcp047_od6_s1_boxes_c0 ++ pcp047_od6_s1_boxes_c1 ++ pcp047_od6_s1_boxes_c2
private theorem pcp047_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      1531 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      4001 512 (pcp047_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_59 <|
  hr
private theorem pcp047_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      3859 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      1531 128 (pcp047_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_119 <|
  hr
private theorem pcp047_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      3859 128 pcp047_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od6_s1_134 <|
  checkOddSegFast_nil (by decide)
theorem pcp047_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 6 48 1 12288 256
      4001 512 pcp047_od6_s1_boxes = true :=
  pcp047_od6_s1_ok_s0 <|
  pcp047_od6_s1_ok_s1 <|
  pcp047_od6_s1_ok_last

theorem pcp047_od6_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 6
        4001 512 12288 256) :=
  pcp047_oddSeg 6 4001 512 (by decide) 12288 256 (by decide)
    pcp047_od6_s1_boxes rfl pcp047_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
