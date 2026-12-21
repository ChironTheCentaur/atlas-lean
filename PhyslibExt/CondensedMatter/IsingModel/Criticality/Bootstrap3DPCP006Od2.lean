/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od2_s0_0 :
    pcp006_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_1 :
    pcp006_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_2 :
    pcp006_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_3 :
    pcp006_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_4 :
    pcp006_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_5 :
    pcp006_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_6 :
    pcp006_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_7 :
    pcp006_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_8 :
    pcp006_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_9 :
    pcp006_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_10 :
    pcp006_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_11 :
    pcp006_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_12 :
    pcp006_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_13 :
    pcp006_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_14 :
    pcp006_odBoxOk 2
      ⟨120, 121, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_15 :
    pcp006_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_16 :
    pcp006_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_17 :
    pcp006_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_18 :
    pcp006_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_19 :
    pcp006_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_20 :
    pcp006_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_21 :
    pcp006_odBoxOk 2
      ⟨248, 249, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_22 :
    pcp006_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_23 :
    pcp006_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_24 :
    pcp006_odBoxOk 2
      ⟨500, 501, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_25 :
    pcp006_odBoxOk 2
      ⟨501, 502, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_26 :
    pcp006_odBoxOk 2
      ⟨1004, 1005, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_27 :
    pcp006_odBoxOk 2
      ⟨2010, 2011, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s0_28 :
    pcp006_odBoxOk 2
      ⟨2011, 2012, 512, 51, 19, 2, false⟩ = true := by
  decide +kernel
def pcp006_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 1, true⟩, ⟨25, 26, 8, 45, 12, 4, true⟩, ⟨52, 53, 16, 45, 10, 1, true⟩,
   ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 11, 1, true⟩, ⟨55, 56, 16, 45, 11, 1, true⟩,
   ⟨112, 113, 32, 45, 11, 1, false⟩, ⟨113, 114, 32, 45, 11, 1, false⟩,
   ⟨114, 115, 32, 45, 11, 1, false⟩, ⟨115, 116, 32, 45, 12, 1, false⟩,
   ⟨116, 117, 32, 45, 12, 1, false⟩, ⟨117, 118, 32, 45, 13, 1, false⟩,
   ⟨118, 119, 32, 45, 13, 1, false⟩, ⟨119, 120, 32, 45, 13, 1, false⟩,
   ⟨120, 121, 32, 45, 15, 1, false⟩, ⟨242, 243, 64, 45, 12, 1, false⟩,
   ⟨243, 244, 64, 45, 13, 1, false⟩, ⟨244, 245, 64, 45, 13, 1, false⟩,
   ⟨245, 246, 64, 45, 13, 1, false⟩, ⟨246, 247, 64, 45, 13, 1, false⟩,
   ⟨247, 248, 64, 45, 13, 1, false⟩, ⟨248, 249, 64, 45, 15, 1, false⟩,
   ⟨498, 499, 128, 45, 13, 1, false⟩, ⟨499, 500, 128, 45, 14, 1, false⟩,
   ⟨500, 501, 128, 45, 15, 1, false⟩, ⟨501, 502, 128, 45, 15, 1, false⟩,
   ⟨1004, 1005, 256, 51, 15, 1, false⟩, ⟨2010, 2011, 512, 51, 16, 1, false⟩,
   ⟨2011, 2012, 512, 51, 19, 2, false⟩]
theorem pcp006_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 2012 512 24 8 pcp006_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od2_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 2
        24 8 2012 512) :=
  pcp006_oddSeg 2 24 8 (by decide) 2012 512 (by decide)
    pcp006_od2_s0_boxes rfl pcp006_od2_s0_ok

theorem pcp006_od2_s1_0 :
    pcp006_odBoxOk 2
      ⟨1110, 1111, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_1 :
    pcp006_odBoxOk 2
      ⟨1111, 1113, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_2 :
    pcp006_odBoxOk 2
      ⟨1113, 1115, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_3 :
    pcp006_odBoxOk 2
      ⟨1115, 1117, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_4 :
    pcp006_odBoxOk 2
      ⟨1117, 1119, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_5 :
    pcp006_odBoxOk 2
      ⟨1119, 1121, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_6 :
    pcp006_odBoxOk 2
      ⟨1121, 1125, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_7 :
    pcp006_odBoxOk 2
      ⟨1125, 1129, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_8 :
    pcp006_odBoxOk 2
      ⟨1129, 1133, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_9 :
    pcp006_odBoxOk 2
      ⟨1133, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_10 :
    pcp006_odBoxOk 2
      ⟨1137, 1141, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_11 :
    pcp006_odBoxOk 2
      ⟨1141, 1145, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_12 :
    pcp006_odBoxOk 2
      ⟨1145, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_13 :
    pcp006_odBoxOk 2
      ⟨1149, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_14 :
    pcp006_odBoxOk 2
      ⟨1153, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_15 :
    pcp006_odBoxOk 2
      ⟨1157, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_16 :
    pcp006_odBoxOk 2
      ⟨1161, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_17 :
    pcp006_odBoxOk 2
      ⟨1165, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_18 :
    pcp006_odBoxOk 2
      ⟨1169, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_19 :
    pcp006_odBoxOk 2
      ⟨1173, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_20 :
    pcp006_odBoxOk 2
      ⟨1177, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_21 :
    pcp006_odBoxOk 2
      ⟨1181, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_22 :
    pcp006_odBoxOk 2
      ⟨1185, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_23 :
    pcp006_odBoxOk 2
      ⟨1189, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_24 :
    pcp006_odBoxOk 2
      ⟨1193, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_25 :
    pcp006_odBoxOk 2
      ⟨1197, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_26 :
    pcp006_odBoxOk 2
      ⟨1201, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_27 :
    pcp006_odBoxOk 2
      ⟨1205, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_28 :
    pcp006_odBoxOk 2
      ⟨1209, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_29 :
    pcp006_odBoxOk 2
      ⟨1213, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_30 :
    pcp006_odBoxOk 2
      ⟨1217, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_31 :
    pcp006_odBoxOk 2
      ⟨1221, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_32 :
    pcp006_odBoxOk 2
      ⟨1225, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_33 :
    pcp006_odBoxOk 2
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_34 :
    pcp006_odBoxOk 2
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_35 :
    pcp006_odBoxOk 2
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_36 :
    pcp006_odBoxOk 2
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_37 :
    pcp006_odBoxOk 2
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_38 :
    pcp006_odBoxOk 2
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_39 :
    pcp006_odBoxOk 2
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_40 :
    pcp006_odBoxOk 2
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_41 :
    pcp006_odBoxOk 2
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_42 :
    pcp006_odBoxOk 2
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_43 :
    pcp006_odBoxOk 2
      ⟨1269, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_44 :
    pcp006_odBoxOk 2
      ⟨1273, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_45 :
    pcp006_odBoxOk 2
      ⟨1277, 1281, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_46 :
    pcp006_odBoxOk 2
      ⟨1281, 1285, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_47 :
    pcp006_odBoxOk 2
      ⟨1285, 1289, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_48 :
    pcp006_odBoxOk 2
      ⟨1289, 1293, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_49 :
    pcp006_odBoxOk 2
      ⟨1293, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_50 :
    pcp006_odBoxOk 2
      ⟨1297, 1301, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_51 :
    pcp006_odBoxOk 2
      ⟨1301, 1305, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_52 :
    pcp006_odBoxOk 2
      ⟨1305, 1309, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_53 :
    pcp006_odBoxOk 2
      ⟨1309, 1311, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_54 :
    pcp006_odBoxOk 2
      ⟨1311, 1313, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_55 :
    pcp006_odBoxOk 2
      ⟨1313, 1315, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_56 :
    pcp006_odBoxOk 2
      ⟨1315, 1317, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_57 :
    pcp006_odBoxOk 2
      ⟨1317, 1319, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_58 :
    pcp006_odBoxOk 2
      ⟨1319, 1321, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_59 :
    pcp006_odBoxOk 2
      ⟨1321, 1323, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_60 :
    pcp006_odBoxOk 2
      ⟨1323, 1325, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_61 :
    pcp006_odBoxOk 2
      ⟨1325, 1326, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_62 :
    pcp006_odBoxOk 2
      ⟨1326, 1327, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_63 :
    pcp006_odBoxOk 2
      ⟨1327, 1328, 256, 49, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s1_64 :
    pcp006_odBoxOk 2
      ⟨2656, 2657, 512, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp006_od2_s1_boxes : List OddFastBox :=
  [⟨1110, 1111, 256, 50, 15, 1, false⟩, ⟨1111, 1113, 256, 44, 16, 1, false⟩,
   ⟨1113, 1115, 256, 44, 15, 1, false⟩, ⟨1115, 1117, 256, 44, 15, 1, false⟩,
   ⟨1117, 1119, 256, 44, 15, 1, false⟩, ⟨1119, 1121, 256, 44, 14, 1, false⟩,
   ⟨1121, 1125, 256, 44, 16, 1, false⟩, ⟨1125, 1129, 256, 44, 15, 1, false⟩,
   ⟨1129, 1133, 256, 44, 15, 1, false⟩, ⟨1133, 1137, 256, 44, 14, 1, false⟩,
   ⟨1137, 1141, 256, 44, 14, 1, false⟩, ⟨1141, 1145, 256, 44, 14, 1, false⟩,
   ⟨1145, 1149, 256, 44, 13, 1, false⟩, ⟨1149, 1153, 256, 44, 13, 1, false⟩,
   ⟨1153, 1157, 256, 44, 13, 1, false⟩, ⟨1157, 1161, 256, 44, 13, 1, false⟩,
   ⟨1161, 1165, 256, 44, 13, 1, false⟩, ⟨1165, 1169, 256, 44, 13, 1, false⟩,
   ⟨1169, 1173, 256, 44, 13, 1, false⟩, ⟨1173, 1177, 256, 44, 13, 1, false⟩,
   ⟨1177, 1181, 256, 44, 13, 1, false⟩, ⟨1181, 1185, 256, 44, 13, 1, false⟩,
   ⟨1185, 1189, 256, 44, 13, 1, false⟩, ⟨1189, 1193, 256, 44, 13, 1, false⟩,
   ⟨1193, 1197, 256, 44, 13, 1, false⟩, ⟨1197, 1201, 256, 44, 13, 1, false⟩,
   ⟨1201, 1205, 256, 44, 13, 1, false⟩, ⟨1205, 1209, 256, 44, 13, 1, false⟩,
   ⟨1209, 1213, 256, 44, 13, 1, false⟩, ⟨1213, 1217, 256, 44, 13, 1, false⟩,
   ⟨1217, 1221, 256, 44, 13, 1, false⟩, ⟨1221, 1225, 256, 44, 13, 1, false⟩,
   ⟨1225, 1229, 256, 44, 13, 1, false⟩, ⟨1229, 1233, 256, 44, 13, 1, false⟩,
   ⟨1233, 1237, 256, 44, 13, 1, false⟩, ⟨1237, 1241, 256, 44, 13, 1, false⟩,
   ⟨1241, 1245, 256, 44, 13, 1, false⟩, ⟨1245, 1249, 256, 44, 13, 1, false⟩,
   ⟨1249, 1253, 256, 44, 13, 1, false⟩, ⟨1253, 1257, 256, 44, 13, 1, false⟩,
   ⟨1257, 1261, 256, 44, 13, 1, false⟩, ⟨1261, 1265, 256, 44, 13, 1, false⟩,
   ⟨1265, 1269, 256, 44, 13, 1, false⟩, ⟨1269, 1273, 256, 44, 13, 1, false⟩,
   ⟨1273, 1277, 256, 44, 13, 1, false⟩, ⟨1277, 1281, 256, 44, 13, 1, false⟩,
   ⟨1281, 1285, 256, 43, 13, 1, false⟩, ⟨1285, 1289, 256, 43, 14, 1, false⟩,
   ⟨1289, 1293, 256, 43, 14, 1, false⟩, ⟨1293, 1297, 256, 43, 14, 1, false⟩,
   ⟨1297, 1301, 256, 43, 15, 1, false⟩, ⟨1301, 1305, 256, 43, 15, 1, false⟩,
   ⟨1305, 1309, 256, 43, 15, 1, false⟩, ⟨1309, 1311, 256, 43, 14, 1, false⟩,
   ⟨1311, 1313, 256, 43, 14, 1, false⟩, ⟨1313, 1315, 256, 43, 14, 1, false⟩,
   ⟨1315, 1317, 256, 43, 15, 1, false⟩, ⟨1317, 1319, 256, 43, 15, 1, false⟩,
   ⟨1319, 1321, 256, 43, 15, 1, false⟩, ⟨1321, 1323, 256, 43, 15, 1, false⟩,
   ⟨1323, 1325, 256, 43, 16, 1, false⟩, ⟨1325, 1326, 256, 49, 15, 1, false⟩,
   ⟨1326, 1327, 256, 49, 16, 1, false⟩, ⟨1327, 1328, 256, 49, 18, 1, false⟩,
   ⟨2656, 2657, 512, 49, 18, 2, false⟩]
theorem pcp006_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 2657 512 1110 256 pcp006_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s1_64 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od2_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 2
        1110 256 2657 512) :=
  pcp006_oddSeg 2 1110 256 (by decide) 2657 512 (by decide)
    pcp006_od2_s1_boxes rfl pcp006_od2_s1_ok

theorem pcp006_od2_s2_0 :
    pcp006_odBoxOk 2
      ⟨2897, 2899, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_1 :
    pcp006_odBoxOk 2
      ⟨2899, 2903, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_2 :
    pcp006_odBoxOk 2
      ⟨2903, 2907, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_3 :
    pcp006_odBoxOk 2
      ⟨2907, 2911, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_4 :
    pcp006_odBoxOk 2
      ⟨2911, 2915, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_5 :
    pcp006_odBoxOk 2
      ⟨2915, 2923, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_6 :
    pcp006_odBoxOk 2
      ⟨2923, 2931, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_7 :
    pcp006_odBoxOk 2
      ⟨2931, 2939, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_8 :
    pcp006_odBoxOk 2
      ⟨2939, 2947, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_9 :
    pcp006_odBoxOk 2
      ⟨2947, 2955, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_10 :
    pcp006_odBoxOk 2
      ⟨2955, 2963, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_11 :
    pcp006_odBoxOk 2
      ⟨2963, 2971, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_12 :
    pcp006_odBoxOk 2
      ⟨2971, 2979, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_13 :
    pcp006_odBoxOk 2
      ⟨2979, 2987, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_14 :
    pcp006_odBoxOk 2
      ⟨2987, 2995, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_15 :
    pcp006_odBoxOk 2
      ⟨2995, 3003, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_16 :
    pcp006_odBoxOk 2
      ⟨3003, 3019, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_17 :
    pcp006_odBoxOk 2
      ⟨3019, 3035, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_18 :
    pcp006_odBoxOk 2
      ⟨3035, 3051, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_19 :
    pcp006_odBoxOk 2
      ⟨3051, 3067, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_20 :
    pcp006_odBoxOk 2
      ⟨3067, 3083, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_21 :
    pcp006_odBoxOk 2
      ⟨3083, 3099, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_22 :
    pcp006_odBoxOk 2
      ⟨3099, 3115, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_23 :
    pcp006_odBoxOk 2
      ⟨3115, 3131, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_24 :
    pcp006_odBoxOk 2
      ⟨3131, 3147, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_25 :
    pcp006_odBoxOk 2
      ⟨3147, 3163, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_26 :
    pcp006_odBoxOk 2
      ⟨3163, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_27 :
    pcp006_odBoxOk 2
      ⟨3179, 3195, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_28 :
    pcp006_odBoxOk 2
      ⟨3195, 3211, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_29 :
    pcp006_odBoxOk 2
      ⟨3211, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_30 :
    pcp006_odBoxOk 2
      ⟨3227, 3243, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_31 :
    pcp006_odBoxOk 2
      ⟨3243, 3259, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_32 :
    pcp006_odBoxOk 2
      ⟨3259, 3275, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_33 :
    pcp006_odBoxOk 2
      ⟨3275, 3291, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_34 :
    pcp006_odBoxOk 2
      ⟨3291, 3323, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_35 :
    pcp006_odBoxOk 2
      ⟨3323, 3355, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_36 :
    pcp006_odBoxOk 2
      ⟨3355, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_37 :
    pcp006_odBoxOk 2
      ⟨3387, 3419, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_38 :
    pcp006_odBoxOk 2
      ⟨3419, 3451, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_39 :
    pcp006_odBoxOk 2
      ⟨3451, 3483, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_40 :
    pcp006_odBoxOk 2
      ⟨3483, 3515, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_41 :
    pcp006_odBoxOk 2
      ⟨3515, 3547, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_42 :
    pcp006_odBoxOk 2
      ⟨3547, 3579, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_43 :
    pcp006_odBoxOk 2
      ⟨3579, 3611, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_44 :
    pcp006_odBoxOk 2
      ⟨3611, 3643, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_45 :
    pcp006_odBoxOk 2
      ⟨3643, 3675, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_46 :
    pcp006_odBoxOk 2
      ⟨3675, 3707, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_47 :
    pcp006_odBoxOk 2
      ⟨3707, 3739, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_48 :
    pcp006_odBoxOk 2
      ⟨3739, 3771, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_49 :
    pcp006_odBoxOk 2
      ⟨3771, 3803, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_50 :
    pcp006_odBoxOk 2
      ⟨3803, 3835, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_51 :
    pcp006_odBoxOk 2
      ⟨3835, 3867, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_52 :
    pcp006_odBoxOk 2
      ⟨3867, 3899, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_53 :
    pcp006_odBoxOk 2
      ⟨3899, 3931, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_54 :
    pcp006_odBoxOk 2
      ⟨3931, 3963, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_55 :
    pcp006_odBoxOk 2
      ⟨3963, 4027, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_56 :
    pcp006_odBoxOk 2
      ⟨4027, 4091, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_57 :
    pcp006_odBoxOk 2
      ⟨4091, 4155, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_58 :
    pcp006_odBoxOk 2
      ⟨4155, 4219, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_59 :
    pcp006_odBoxOk 2
      ⟨4219, 4283, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_60 :
    pcp006_odBoxOk 2
      ⟨4283, 4347, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_61 :
    pcp006_odBoxOk 2
      ⟨4347, 4411, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_62 :
    pcp006_odBoxOk 2
      ⟨4411, 4475, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_63 :
    pcp006_odBoxOk 2
      ⟨4475, 4539, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_64 :
    pcp006_odBoxOk 2
      ⟨4539, 4603, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_65 :
    pcp006_odBoxOk 2
      ⟨4603, 4667, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_66 :
    pcp006_odBoxOk 2
      ⟨4667, 4731, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_67 :
    pcp006_odBoxOk 2
      ⟨4731, 4795, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_68 :
    pcp006_odBoxOk 2
      ⟨4795, 4859, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_69 :
    pcp006_odBoxOk 2
      ⟨4859, 4923, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_70 :
    pcp006_odBoxOk 2
      ⟨4923, 4987, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_71 :
    pcp006_odBoxOk 2
      ⟨4987, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_72 :
    pcp006_odBoxOk 2
      ⟨5051, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_73 :
    pcp006_odBoxOk 2
      ⟨5115, 5179, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_74 :
    pcp006_odBoxOk 2
      ⟨5179, 5243, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_75 :
    pcp006_odBoxOk 2
      ⟨5243, 5307, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_76 :
    pcp006_odBoxOk 2
      ⟨5307, 5371, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_77 :
    pcp006_odBoxOk 2
      ⟨5371, 5499, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_78 :
    pcp006_odBoxOk 2
      ⟨5499, 5627, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_79 :
    pcp006_odBoxOk 2
      ⟨5627, 5755, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_80 :
    pcp006_odBoxOk 2
      ⟨5755, 5883, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_81 :
    pcp006_odBoxOk 2
      ⟨5883, 6011, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_82 :
    pcp006_odBoxOk 2
      ⟨6011, 6139, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_83 :
    pcp006_odBoxOk 2
      ⟨6139, 6267, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_84 :
    pcp006_odBoxOk 2
      ⟨6267, 6395, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_85 :
    pcp006_odBoxOk 2
      ⟨6395, 6523, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_86 :
    pcp006_odBoxOk 2
      ⟨6523, 6651, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_87 :
    pcp006_odBoxOk 2
      ⟨6651, 6779, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_88 :
    pcp006_odBoxOk 2
      ⟨6779, 6907, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_89 :
    pcp006_odBoxOk 2
      ⟨6907, 7035, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_90 :
    pcp006_odBoxOk 2
      ⟨7035, 7163, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_91 :
    pcp006_odBoxOk 2
      ⟨7163, 7291, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_92 :
    pcp006_odBoxOk 2
      ⟨7291, 7419, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_93 :
    pcp006_odBoxOk 2
      ⟨7419, 7547, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_94 :
    pcp006_odBoxOk 2
      ⟨7547, 7675, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_95 :
    pcp006_odBoxOk 2
      ⟨7675, 7803, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_96 :
    pcp006_odBoxOk 2
      ⟨7803, 8059, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_97 :
    pcp006_odBoxOk 2
      ⟨8059, 8315, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_98 :
    pcp006_odBoxOk 2
      ⟨8315, 8571, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_99 :
    pcp006_odBoxOk 2
      ⟨8571, 8827, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_100 :
    pcp006_odBoxOk 2
      ⟨8827, 9083, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_101 :
    pcp006_odBoxOk 2
      ⟨9083, 9339, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_102 :
    pcp006_odBoxOk 2
      ⟨9339, 9595, 512, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_103 :
    pcp006_odBoxOk 2
      ⟨9595, 9851, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_104 :
    pcp006_odBoxOk 2
      ⟨9851, 10107, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_105 :
    pcp006_odBoxOk 2
      ⟨10107, 10363, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_106 :
    pcp006_odBoxOk 2
      ⟨10363, 10619, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_107 :
    pcp006_odBoxOk 2
      ⟨10619, 10875, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_108 :
    pcp006_odBoxOk 2
      ⟨10875, 11131, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_109 :
    pcp006_odBoxOk 2
      ⟨11131, 11387, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_110 :
    pcp006_odBoxOk 2
      ⟨11387, 11643, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_111 :
    pcp006_odBoxOk 2
      ⟨11643, 11899, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_112 :
    pcp006_odBoxOk 2
      ⟨11899, 12411, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_113 :
    pcp006_odBoxOk 2
      ⟨12411, 12923, 512, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_114 :
    pcp006_odBoxOk 2
      ⟨12923, 13435, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_115 :
    pcp006_odBoxOk 2
      ⟨13435, 13947, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_116 :
    pcp006_odBoxOk 2
      ⟨13947, 14459, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_117 :
    pcp006_odBoxOk 2
      ⟨14459, 14971, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_118 :
    pcp006_odBoxOk 2
      ⟨14971, 15483, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_119 :
    pcp006_odBoxOk 2
      ⟨15483, 15995, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_120 :
    pcp006_odBoxOk 2
      ⟨15995, 16507, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_121 :
    pcp006_odBoxOk 2
      ⟨16507, 17019, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_122 :
    pcp006_odBoxOk 2
      ⟨17019, 17531, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_123 :
    pcp006_odBoxOk 2
      ⟨17531, 18043, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_124 :
    pcp006_odBoxOk 2
      ⟨18043, 18555, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_125 :
    pcp006_odBoxOk 2
      ⟨18555, 19067, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_126 :
    pcp006_odBoxOk 2
      ⟨19067, 19579, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_127 :
    pcp006_odBoxOk 2
      ⟨19579, 20603, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_128 :
    pcp006_odBoxOk 2
      ⟨20603, 21627, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_129 :
    pcp006_odBoxOk 2
      ⟨21627, 22651, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_130 :
    pcp006_odBoxOk 2
      ⟨45302, 47227, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od2_s2_131 :
    pcp006_odBoxOk 2
      ⟨47227, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od2_s2_boxes_c0 : List OddFastBox :=
  [⟨2897, 2899, 512, 49, 15, 1, false⟩, ⟨2899, 2903, 512, 43, 15, 1, false⟩,
   ⟨2903, 2907, 512, 43, 15, 1, false⟩, ⟨2907, 2911, 512, 43, 14, 1, false⟩,
   ⟨2911, 2915, 512, 43, 13, 1, false⟩, ⟨2915, 2923, 512, 43, 15, 1, false⟩,
   ⟨2923, 2931, 512, 43, 14, 1, false⟩, ⟨2931, 2939, 512, 43, 13, 1, false⟩,
   ⟨2939, 2947, 512, 43, 13, 1, false⟩, ⟨2947, 2955, 512, 43, 13, 1, false⟩,
   ⟨2955, 2963, 512, 43, 13, 1, false⟩, ⟨2963, 2971, 512, 43, 13, 1, false⟩,
   ⟨2971, 2979, 512, 43, 13, 1, false⟩, ⟨2979, 2987, 512, 43, 12, 1, false⟩,
   ⟨2987, 2995, 512, 43, 12, 1, false⟩, ⟨2995, 3003, 512, 43, 12, 1, false⟩,
   ⟨3003, 3019, 512, 43, 15, 1, false⟩, ⟨3019, 3035, 512, 43, 13, 1, false⟩,
   ⟨3035, 3051, 512, 43, 13, 1, false⟩, ⟨3051, 3067, 512, 43, 12, 1, false⟩,
   ⟨3067, 3083, 512, 43, 12, 1, false⟩, ⟨3083, 3099, 512, 42, 12, 1, false⟩,
   ⟨3099, 3115, 512, 42, 11, 1, false⟩, ⟨3115, 3131, 512, 42, 11, 1, false⟩,
   ⟨3131, 3147, 512, 42, 11, 1, false⟩, ⟨3147, 3163, 512, 42, 11, 1, false⟩,
   ⟨3163, 3179, 512, 42, 11, 1, false⟩, ⟨3179, 3195, 512, 42, 11, 1, false⟩,
   ⟨3195, 3211, 512, 42, 11, 1, false⟩, ⟨3211, 3227, 512, 42, 11, 1, false⟩,
   ⟨3227, 3243, 512, 42, 11, 1, false⟩, ⟨3243, 3259, 512, 42, 10, 1, false⟩,
   ⟨3259, 3275, 512, 42, 10, 1, false⟩, ⟨3275, 3291, 512, 42, 10, 1, false⟩,
   ⟨3291, 3323, 512, 42, 13, 1, false⟩, ⟨3323, 3355, 512, 42, 11, 1, false⟩,
   ⟨3355, 3387, 512, 42, 11, 1, false⟩, ⟨3387, 3419, 512, 42, 11, 1, false⟩,
   ⟨3419, 3451, 512, 42, 11, 1, false⟩, ⟨3451, 3483, 512, 42, 10, 1, false⟩,
   ⟨3483, 3515, 512, 42, 10, 1, false⟩, ⟨3515, 3547, 512, 42, 10, 1, false⟩,
   ⟨3547, 3579, 512, 42, 9, 1, false⟩, ⟨3579, 3611, 512, 42, 9, 1, false⟩,
   ⟨3611, 3643, 512, 41, 9, 1, false⟩, ⟨3643, 3675, 512, 41, 9, 1, false⟩,
   ⟨3675, 3707, 512, 41, 9, 1, false⟩, ⟨3707, 3739, 512, 41, 9, 1, false⟩,
   ⟨3739, 3771, 512, 41, 9, 1, false⟩, ⟨3771, 3803, 512, 41, 9, 1, false⟩,
   ⟨3803, 3835, 512, 41, 9, 1, false⟩, ⟨3835, 3867, 512, 41, 9, 1, false⟩,
   ⟨3867, 3899, 512, 41, 9, 1, false⟩, ⟨3899, 3931, 512, 41, 8, 1, false⟩,
   ⟨3931, 3963, 512, 41, 8, 1, false⟩, ⟨3963, 4027, 512, 41, 11, 1, false⟩,
   ⟨4027, 4091, 512, 41, 10, 1, false⟩, ⟨4091, 4155, 512, 41, 9, 1, false⟩,
   ⟨4155, 4219, 512, 40, 9, 1, false⟩, ⟨4219, 4283, 512, 40, 9, 1, false⟩]
def pcp006_od2_s2_boxes_c1 : List OddFastBox :=
  [⟨4283, 4347, 512, 40, 9, 1, false⟩, ⟨4347, 4411, 512, 40, 8, 1, false⟩,
   ⟨4411, 4475, 512, 40, 8, 1, false⟩, ⟨4475, 4539, 512, 40, 8, 1, false⟩,
   ⟨4539, 4603, 512, 40, 8, 1, false⟩, ⟨4603, 4667, 512, 40, 7, 1, false⟩,
   ⟨4667, 4731, 512, 39, 7, 1, false⟩, ⟨4731, 4795, 512, 39, 7, 1, false⟩,
   ⟨4795, 4859, 512, 39, 7, 1, false⟩, ⟨4859, 4923, 512, 39, 7, 1, false⟩,
   ⟨4923, 4987, 512, 39, 7, 1, false⟩, ⟨4987, 5051, 512, 39, 7, 1, false⟩,
   ⟨5051, 5115, 512, 39, 7, 1, false⟩, ⟨5115, 5179, 512, 39, 7, 1, false⟩,
   ⟨5179, 5243, 512, 38, 7, 1, false⟩, ⟨5243, 5307, 512, 38, 6, 1, false⟩,
   ⟨5307, 5371, 512, 38, 6, 1, false⟩, ⟨5371, 5499, 512, 38, 9, 1, false⟩,
   ⟨5499, 5627, 512, 38, 8, 1, false⟩, ⟨5627, 5755, 512, 38, 7, 1, false⟩,
   ⟨5755, 5883, 512, 37, 7, 1, false⟩, ⟨5883, 6011, 512, 37, 7, 1, false⟩,
   ⟨6011, 6139, 512, 37, 7, 1, false⟩, ⟨6139, 6267, 512, 37, 6, 1, false⟩,
   ⟨6267, 6395, 512, 36, 6, 1, false⟩, ⟨6395, 6523, 512, 36, 6, 1, false⟩,
   ⟨6523, 6651, 512, 36, 6, 1, false⟩, ⟨6651, 6779, 512, 36, 6, 1, false⟩,
   ⟨6779, 6907, 512, 35, 5, 1, false⟩, ⟨6907, 7035, 512, 35, 5, 1, false⟩,
   ⟨7035, 7163, 512, 35, 5, 1, false⟩, ⟨7163, 7291, 512, 35, 5, 1, false⟩,
   ⟨7291, 7419, 512, 34, 5, 1, false⟩, ⟨7419, 7547, 512, 34, 5, 1, false⟩,
   ⟨7547, 7675, 512, 34, 5, 1, false⟩, ⟨7675, 7803, 512, 34, 5, 1, false⟩,
   ⟨7803, 8059, 512, 33, 7, 1, false⟩, ⟨8059, 8315, 512, 33, 7, 1, false⟩,
   ⟨8315, 8571, 512, 32, 6, 1, false⟩, ⟨8571, 8827, 512, 32, 6, 1, false⟩,
   ⟨8827, 9083, 512, 31, 5, 1, false⟩, ⟨9083, 9339, 512, 31, 5, 1, false⟩,
   ⟨9339, 9595, 512, 30, 8, 0, false⟩, ⟨9595, 9851, 512, 30, 6, 0, false⟩,
   ⟨9851, 10107, 512, 29, 5, 0, false⟩, ⟨10107, 10363, 512, 29, 5, 0, false⟩,
   ⟨10363, 10619, 512, 28, 5, 0, false⟩, ⟨10619, 10875, 512, 28, 5, 0, false⟩,
   ⟨10875, 11131, 512, 27, 5, 0, false⟩, ⟨11131, 11387, 512, 27, 5, 0, false⟩,
   ⟨11387, 11643, 512, 26, 5, 0, false⟩, ⟨11643, 11899, 512, 26, 4, 0, false⟩,
   ⟨11899, 12411, 512, 25, 7, 1, false⟩, ⟨12411, 12923, 512, 24, 8, 0, false⟩,
   ⟨12923, 13435, 512, 23, 6, 0, false⟩, ⟨13435, 13947, 512, 22, 5, 0, false⟩,
   ⟨13947, 14459, 512, 21, 5, 0, false⟩, ⟨14459, 14971, 512, 20, 5, 0, false⟩,
   ⟨14971, 15483, 512, 19, 5, 0, false⟩, ⟨15483, 15995, 512, 18, 5, 0, false⟩]
def pcp006_od2_s2_boxes_c2 : List OddFastBox :=
  [⟨15995, 16507, 512, 17, 5, 0, false⟩, ⟨16507, 17019, 512, 16, 5, 0, false⟩,
   ⟨17019, 17531, 512, 15, 4, 0, false⟩, ⟨17531, 18043, 512, 14, 4, 0, false⟩,
   ⟨18043, 18555, 512, 13, 4, 0, false⟩, ⟨18555, 19067, 512, 12, 4, 0, false⟩,
   ⟨19067, 19579, 512, 11, 4, 0, false⟩, ⟨19579, 20603, 512, 10, 7, 1, false⟩,
   ⟨20603, 21627, 512, 8, 6, 0, false⟩, ⟨21627, 22651, 512, 6, 5, 0, false⟩,
   ⟨45302, 47227, 1024, 4, 4, 0, false⟩, ⟨47227, 49152, 1024, 2, 2, 0, false⟩]
def pcp006_od2_s2_boxes : List OddFastBox :=
  pcp006_od2_s2_boxes_c0 ++ pcp006_od2_s2_boxes_c1 ++ pcp006_od2_s2_boxes_c2
private theorem pcp006_od2_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      4283 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      2897 512 (pcp006_od2_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_59 <|
  hr
private theorem pcp006_od2_s2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      15995 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      4283 512 (pcp006_od2_s2_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_119 <|
  hr
private theorem pcp006_od2_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      15995 512 pcp006_od2_s2_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od2_s2_131 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 2 48 1 49152 1024
      2897 512 pcp006_od2_s2_boxes = true :=
  pcp006_od2_s2_ok_s0 <|
  pcp006_od2_s2_ok_s1 <|
  pcp006_od2_s2_ok_last

theorem pcp006_od2_s2 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 2
        2897 512 49152 1024) :=
  pcp006_oddSeg 2 2897 512 (by decide) 49152 1024 (by decide)
    pcp006_od2_s2_boxes rfl pcp006_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
