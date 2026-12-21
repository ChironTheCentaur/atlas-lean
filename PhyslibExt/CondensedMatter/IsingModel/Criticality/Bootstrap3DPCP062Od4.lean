/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od4_s0_0 :
    pcp062_odBoxOk 4
      ⟨320, 321, 64, 43, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_1 :
    pcp062_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_2 :
    pcp062_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_3 :
    pcp062_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_4 :
    pcp062_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_5 :
    pcp062_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_6 :
    pcp062_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_7 :
    pcp062_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_8 :
    pcp062_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_9 :
    pcp062_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_10 :
    pcp062_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_11 :
    pcp062_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_12 :
    pcp062_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_13 :
    pcp062_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_14 :
    pcp062_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_15 :
    pcp062_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_16 :
    pcp062_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_17 :
    pcp062_odBoxOk 4
      ⟨385, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_18 :
    pcp062_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_19 :
    pcp062_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_20 :
    pcp062_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_21 :
    pcp062_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_22 :
    pcp062_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s0_23 :
    pcp062_odBoxOk 4
      ⟨1563, 1564, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
def pcp062_od4_s0_boxes : List OddFastBox :=
  [⟨320, 321, 64, 43, 16, 4, true⟩, ⟨321, 323, 64, 43, 11, 1, true⟩,
   ⟨323, 327, 64, 43, 11, 1, true⟩, ⟨327, 331, 64, 43, 10, 1, true⟩,
   ⟨331, 339, 64, 43, 12, 4, true⟩, ⟨339, 347, 64, 43, 12, 1, true⟩,
   ⟨347, 355, 64, 43, 13, 4, true⟩, ⟨355, 359, 64, 43, 10, 1, false⟩,
   ⟨359, 363, 64, 43, 11, 1, false⟩, ⟨363, 367, 64, 43, 11, 1, false⟩,
   ⟨367, 371, 64, 43, 11, 1, false⟩, ⟨371, 375, 64, 43, 13, 1, false⟩,
   ⟨375, 377, 64, 43, 10, 1, false⟩, ⟨377, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 381, 64, 43, 11, 1, false⟩, ⟨381, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 385, 64, 43, 12, 1, false⟩, ⟨385, 387, 64, 42, 14, 1, false⟩,
   ⟨387, 388, 64, 42, 12, 1, false⟩, ⟨388, 389, 64, 42, 13, 1, false⟩,
   ⟨389, 390, 64, 42, 15, 1, false⟩, ⟨780, 781, 128, 42, 14, 1, false⟩,
   ⟨1562, 1563, 256, 48, 14, 1, false⟩, ⟨1563, 1564, 256, 48, 16, 1, false⟩]
theorem pcp062_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 1564 256 320 64 pcp062_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od4_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 4
        320 64 1564 256) :=
  pcp062_oddSeg 4 320 64 (by decide) 1564 256 (by decide)
    pcp062_od4_s0_boxes rfl pcp062_od4_s0_ok

theorem pcp062_od4_s1_0 :
    pcp062_odBoxOk 4
      ⟨790, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_1 :
    pcp062_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_2 :
    pcp062_odBoxOk 4
      ⟨793, 795, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_3 :
    pcp062_odBoxOk 4
      ⟨795, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_4 :
    pcp062_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_5 :
    pcp062_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_6 :
    pcp062_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_7 :
    pcp062_odBoxOk 4
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_8 :
    pcp062_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_9 :
    pcp062_odBoxOk 4
      ⟨817, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_10 :
    pcp062_odBoxOk 4
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_11 :
    pcp062_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_12 :
    pcp062_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_13 :
    pcp062_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_14 :
    pcp062_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_15 :
    pcp062_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_16 :
    pcp062_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_17 :
    pcp062_odBoxOk 4
      ⟨881, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_18 :
    pcp062_odBoxOk 4
      ⟨897, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_19 :
    pcp062_odBoxOk 4
      ⟨913, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_20 :
    pcp062_odBoxOk 4
      ⟨929, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_21 :
    pcp062_odBoxOk 4
      ⟨945, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_22 :
    pcp062_odBoxOk 4
      ⟨961, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_23 :
    pcp062_odBoxOk 4
      ⟨977, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_24 :
    pcp062_odBoxOk 4
      ⟨993, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_25 :
    pcp062_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_26 :
    pcp062_odBoxOk 4
      ⟨1025, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_27 :
    pcp062_odBoxOk 4
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_28 :
    pcp062_odBoxOk 4
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_29 :
    pcp062_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_30 :
    pcp062_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_31 :
    pcp062_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_32 :
    pcp062_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_33 :
    pcp062_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_34 :
    pcp062_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_35 :
    pcp062_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_36 :
    pcp062_odBoxOk 4
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_37 :
    pcp062_odBoxOk 4
      ⟨1201, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_38 :
    pcp062_odBoxOk 4
      ⟨1217, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_39 :
    pcp062_odBoxOk 4
      ⟨1233, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_40 :
    pcp062_odBoxOk 4
      ⟨1249, 1265, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_41 :
    pcp062_odBoxOk 4
      ⟨1265, 1281, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_42 :
    pcp062_odBoxOk 4
      ⟨1281, 1297, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_43 :
    pcp062_odBoxOk 4
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_44 :
    pcp062_odBoxOk 4
      ⟨1305, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_45 :
    pcp062_odBoxOk 4
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_46 :
    pcp062_odBoxOk 4
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_47 :
    pcp062_odBoxOk 4
      ⟨1329, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_48 :
    pcp062_odBoxOk 4
      ⟨1337, 1345, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_49 :
    pcp062_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_50 :
    pcp062_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_51 :
    pcp062_odBoxOk 4
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_52 :
    pcp062_odBoxOk 4
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_53 :
    pcp062_odBoxOk 4
      ⟨1377, 1385, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_54 :
    pcp062_odBoxOk 4
      ⟨1385, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_55 :
    pcp062_odBoxOk 4
      ⟨1389, 1393, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_56 :
    pcp062_odBoxOk 4
      ⟨1393, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_57 :
    pcp062_odBoxOk 4
      ⟨1397, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_58 :
    pcp062_odBoxOk 4
      ⟨1401, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_59 :
    pcp062_odBoxOk 4
      ⟨1405, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_60 :
    pcp062_odBoxOk 4
      ⟨1409, 1413, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_61 :
    pcp062_odBoxOk 4
      ⟨1413, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_62 :
    pcp062_odBoxOk 4
      ⟨1417, 1421, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_63 :
    pcp062_odBoxOk 4
      ⟨1421, 1425, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_64 :
    pcp062_odBoxOk 4
      ⟨1425, 1433, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_65 :
    pcp062_odBoxOk 4
      ⟨1433, 1441, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_66 :
    pcp062_odBoxOk 4
      ⟨1441, 1449, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_67 :
    pcp062_odBoxOk 4
      ⟨1449, 1457, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_68 :
    pcp062_odBoxOk 4
      ⟨1457, 1465, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_69 :
    pcp062_odBoxOk 4
      ⟨1465, 1473, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_70 :
    pcp062_odBoxOk 4
      ⟨1473, 1481, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_71 :
    pcp062_odBoxOk 4
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_72 :
    pcp062_odBoxOk 4
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_73 :
    pcp062_odBoxOk 4
      ⟨1497, 1513, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_74 :
    pcp062_odBoxOk 4
      ⟨1513, 1529, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_75 :
    pcp062_odBoxOk 4
      ⟨1529, 1545, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_76 :
    pcp062_odBoxOk 4
      ⟨1545, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_77 :
    pcp062_odBoxOk 4
      ⟨1561, 1577, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_78 :
    pcp062_odBoxOk 4
      ⟨1577, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_79 :
    pcp062_odBoxOk 4
      ⟨1593, 1609, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_80 :
    pcp062_odBoxOk 4
      ⟨1609, 1625, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_81 :
    pcp062_odBoxOk 4
      ⟨1625, 1641, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_82 :
    pcp062_odBoxOk 4
      ⟨1641, 1657, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_83 :
    pcp062_odBoxOk 4
      ⟨1657, 1689, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_84 :
    pcp062_odBoxOk 4
      ⟨1689, 1721, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_85 :
    pcp062_odBoxOk 4
      ⟨1721, 1753, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_86 :
    pcp062_odBoxOk 4
      ⟨1753, 1785, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_87 :
    pcp062_odBoxOk 4
      ⟨1785, 1817, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_88 :
    pcp062_odBoxOk 4
      ⟨1817, 1849, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_89 :
    pcp062_odBoxOk 4
      ⟨1849, 1881, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_90 :
    pcp062_odBoxOk 4
      ⟨1881, 1913, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_91 :
    pcp062_odBoxOk 4
      ⟨1913, 1945, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_92 :
    pcp062_odBoxOk 4
      ⟨1945, 1977, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_93 :
    pcp062_odBoxOk 4
      ⟨1977, 2009, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_94 :
    pcp062_odBoxOk 4
      ⟨2009, 2041, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_95 :
    pcp062_odBoxOk 4
      ⟨2041, 2105, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_96 :
    pcp062_odBoxOk 4
      ⟨2105, 2169, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_97 :
    pcp062_odBoxOk 4
      ⟨2169, 2233, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_98 :
    pcp062_odBoxOk 4
      ⟨2233, 2297, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_99 :
    pcp062_odBoxOk 4
      ⟨2297, 2361, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_100 :
    pcp062_odBoxOk 4
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_101 :
    pcp062_odBoxOk 4
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_102 :
    pcp062_odBoxOk 4
      ⟨2489, 2553, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_103 :
    pcp062_odBoxOk 4
      ⟨2553, 2617, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_104 :
    pcp062_odBoxOk 4
      ⟨2617, 2681, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_105 :
    pcp062_odBoxOk 4
      ⟨2681, 2745, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_106 :
    pcp062_odBoxOk 4
      ⟨2745, 2809, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_107 :
    pcp062_odBoxOk 4
      ⟨2809, 2873, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_108 :
    pcp062_odBoxOk 4
      ⟨2873, 2937, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_109 :
    pcp062_odBoxOk 4
      ⟨2937, 3065, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_110 :
    pcp062_odBoxOk 4
      ⟨3065, 3193, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_111 :
    pcp062_odBoxOk 4
      ⟨3193, 3321, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_112 :
    pcp062_odBoxOk 4
      ⟨3321, 3449, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_113 :
    pcp062_odBoxOk 4
      ⟨3449, 3577, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_114 :
    pcp062_odBoxOk 4
      ⟨3577, 3705, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_115 :
    pcp062_odBoxOk 4
      ⟨3705, 3833, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_116 :
    pcp062_odBoxOk 4
      ⟨3833, 3961, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_117 :
    pcp062_odBoxOk 4
      ⟨3961, 4089, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_118 :
    pcp062_odBoxOk 4
      ⟨4089, 4217, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_119 :
    pcp062_odBoxOk 4
      ⟨4217, 4345, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_120 :
    pcp062_odBoxOk 4
      ⟨4345, 4473, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_121 :
    pcp062_odBoxOk 4
      ⟨4473, 4601, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_122 :
    pcp062_odBoxOk 4
      ⟨4601, 4729, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_123 :
    pcp062_odBoxOk 4
      ⟨4729, 4857, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_124 :
    pcp062_odBoxOk 4
      ⟨4857, 5113, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_125 :
    pcp062_odBoxOk 4
      ⟨5113, 5369, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_126 :
    pcp062_odBoxOk 4
      ⟨5369, 5625, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_127 :
    pcp062_odBoxOk 4
      ⟨5625, 5881, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od4_s1_128 :
    pcp062_odBoxOk 4
      ⟨5881, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp062_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨790, 791, 128, 42, 13, 1, false⟩, ⟨791, 793, 128, 42, 13, 1, false⟩,
   ⟨793, 795, 128, 42, 13, 1, false⟩, ⟨795, 797, 128, 42, 12, 1, false⟩,
   ⟨797, 801, 128, 42, 13, 1, false⟩, ⟨801, 805, 128, 42, 11, 1, false⟩,
   ⟨805, 809, 128, 42, 11, 1, false⟩, ⟨809, 813, 128, 42, 11, 1, false⟩,
   ⟨813, 817, 128, 42, 10, 1, false⟩, ⟨817, 825, 128, 42, 12, 1, false⟩,
   ⟨825, 833, 128, 42, 11, 1, false⟩, ⟨833, 841, 128, 42, 10, 1, false⟩,
   ⟨841, 849, 128, 42, 9, 1, false⟩, ⟨849, 857, 128, 42, 9, 1, false⟩,
   ⟨857, 865, 128, 42, 9, 1, false⟩, ⟨865, 873, 128, 42, 9, 1, false⟩,
   ⟨873, 881, 128, 42, 8, 1, false⟩, ⟨881, 897, 128, 42, 11, 1, false⟩,
   ⟨897, 913, 128, 41, 9, 1, false⟩, ⟨913, 929, 128, 41, 9, 1, false⟩,
   ⟨929, 945, 128, 41, 9, 1, false⟩, ⟨945, 961, 128, 41, 8, 1, false⟩,
   ⟨961, 977, 128, 41, 8, 1, false⟩, ⟨977, 993, 128, 41, 8, 1, false⟩,
   ⟨993, 1009, 128, 41, 8, 1, false⟩, ⟨1009, 1025, 128, 41, 8, 1, false⟩,
   ⟨1025, 1041, 128, 40, 8, 1, false⟩, ⟨1041, 1057, 128, 40, 7, 1, false⟩,
   ⟨1057, 1073, 128, 40, 7, 1, false⟩, ⟨1073, 1089, 128, 40, 7, 1, false⟩,
   ⟨1089, 1105, 128, 40, 7, 1, false⟩, ⟨1105, 1121, 128, 40, 7, 1, false⟩,
   ⟨1121, 1137, 128, 40, 7, 1, false⟩, ⟨1137, 1153, 128, 40, 7, 1, false⟩,
   ⟨1153, 1169, 128, 39, 7, 1, false⟩, ⟨1169, 1185, 128, 39, 7, 1, false⟩,
   ⟨1185, 1201, 128, 39, 8, 1, false⟩, ⟨1201, 1217, 128, 39, 8, 1, false⟩,
   ⟨1217, 1233, 128, 39, 8, 1, false⟩, ⟨1233, 1249, 128, 39, 8, 1, false⟩,
   ⟨1249, 1265, 128, 39, 9, 1, false⟩, ⟨1265, 1281, 128, 39, 9, 1, false⟩,
   ⟨1281, 1297, 128, 38, 10, 1, false⟩, ⟨1297, 1305, 128, 38, 7, 1, false⟩,
   ⟨1305, 1313, 128, 38, 7, 1, false⟩, ⟨1313, 1321, 128, 38, 8, 1, false⟩,
   ⟨1321, 1329, 128, 38, 8, 1, false⟩, ⟨1329, 1337, 128, 38, 8, 1, false⟩,
   ⟨1337, 1345, 128, 38, 8, 1, false⟩, ⟨1345, 1353, 128, 38, 9, 1, false⟩,
   ⟨1353, 1361, 128, 38, 9, 1, false⟩, ⟨1361, 1369, 128, 38, 9, 1, false⟩,
   ⟨1369, 1377, 128, 38, 9, 1, false⟩, ⟨1377, 1385, 128, 38, 10, 1, false⟩,
   ⟨1385, 1389, 128, 38, 9, 1, false⟩, ⟨1389, 1393, 128, 38, 9, 1, false⟩,
   ⟨1393, 1397, 128, 38, 9, 1, false⟩, ⟨1397, 1401, 128, 38, 9, 1, false⟩,
   ⟨1401, 1405, 128, 38, 9, 1, false⟩, ⟨1405, 1409, 128, 38, 9, 1, false⟩]
def pcp062_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨1409, 1413, 128, 37, 9, 1, false⟩, ⟨1413, 1417, 128, 37, 9, 1, false⟩,
   ⟨1417, 1421, 128, 37, 9, 1, false⟩, ⟨1421, 1425, 128, 37, 9, 1, false⟩,
   ⟨1425, 1433, 128, 37, 11, 1, false⟩, ⟨1433, 1441, 128, 37, 9, 1, false⟩,
   ⟨1441, 1449, 128, 37, 9, 1, false⟩, ⟨1449, 1457, 128, 37, 9, 1, false⟩,
   ⟨1457, 1465, 128, 37, 8, 1, false⟩, ⟨1465, 1473, 128, 37, 8, 1, false⟩,
   ⟨1473, 1481, 128, 37, 8, 1, false⟩, ⟨1481, 1489, 128, 37, 7, 1, false⟩,
   ⟨1489, 1497, 128, 37, 7, 1, false⟩, ⟨1497, 1513, 128, 37, 11, 1, false⟩,
   ⟨1513, 1529, 128, 37, 8, 1, false⟩, ⟨1529, 1545, 128, 37, 8, 1, false⟩,
   ⟨1545, 1561, 128, 36, 7, 1, false⟩, ⟨1561, 1577, 128, 36, 7, 1, false⟩,
   ⟨1577, 1593, 128, 36, 7, 1, false⟩, ⟨1593, 1609, 128, 36, 7, 1, false⟩,
   ⟨1609, 1625, 128, 36, 6, 1, false⟩, ⟨1625, 1641, 128, 36, 6, 1, false⟩,
   ⟨1641, 1657, 128, 36, 6, 1, false⟩, ⟨1657, 1689, 128, 36, 9, 1, false⟩,
   ⟨1689, 1721, 128, 35, 7, 1, false⟩, ⟨1721, 1753, 128, 35, 7, 1, false⟩,
   ⟨1753, 1785, 128, 35, 6, 1, false⟩, ⟨1785, 1817, 128, 35, 6, 1, false⟩,
   ⟨1817, 1849, 128, 34, 6, 1, false⟩, ⟨1849, 1881, 128, 34, 5, 1, false⟩,
   ⟨1881, 1913, 128, 34, 5, 1, false⟩, ⟨1913, 1945, 128, 34, 5, 1, false⟩,
   ⟨1945, 1977, 128, 33, 5, 1, false⟩, ⟨1977, 2009, 128, 33, 5, 1, false⟩,
   ⟨2009, 2041, 128, 33, 5, 1, false⟩, ⟨2041, 2105, 128, 33, 7, 1, false⟩,
   ⟨2105, 2169, 128, 32, 6, 1, false⟩, ⟨2169, 2233, 128, 32, 6, 1, false⟩,
   ⟨2233, 2297, 128, 31, 5, 1, false⟩, ⟨2297, 2361, 128, 31, 6, 0, false⟩,
   ⟨2361, 2425, 128, 30, 5, 0, false⟩, ⟨2425, 2489, 128, 30, 5, 0, false⟩,
   ⟨2489, 2553, 128, 29, 5, 0, false⟩, ⟨2553, 2617, 128, 29, 5, 0, false⟩,
   ⟨2617, 2681, 128, 28, 5, 0, false⟩, ⟨2681, 2745, 128, 28, 5, 0, false⟩,
   ⟨2745, 2809, 128, 27, 4, 0, false⟩, ⟨2809, 2873, 128, 27, 4, 0, false⟩,
   ⟨2873, 2937, 128, 26, 4, 0, false⟩, ⟨2937, 3065, 128, 26, 7, 1, false⟩,
   ⟨3065, 3193, 128, 25, 6, 0, false⟩, ⟨3193, 3321, 128, 24, 5, 0, false⟩,
   ⟨3321, 3449, 128, 23, 5, 0, false⟩, ⟨3449, 3577, 128, 22, 5, 0, false⟩,
   ⟨3577, 3705, 128, 21, 5, 0, false⟩, ⟨3705, 3833, 128, 20, 5, 0, false⟩,
   ⟨3833, 3961, 128, 19, 5, 0, false⟩, ⟨3961, 4089, 128, 18, 5, 0, false⟩,
   ⟨4089, 4217, 128, 17, 4, 0, false⟩, ⟨4217, 4345, 128, 16, 4, 0, false⟩]
def pcp062_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨4345, 4473, 128, 15, 4, 0, false⟩, ⟨4473, 4601, 128, 14, 4, 0, false⟩,
   ⟨4601, 4729, 128, 13, 4, 0, false⟩, ⟨4729, 4857, 128, 12, 4, 0, false⟩,
   ⟨4857, 5113, 128, 11, 7, 0, false⟩, ⟨5113, 5369, 128, 9, 5, 0, false⟩,
   ⟨5369, 5625, 128, 7, 5, 0, false⟩, ⟨5625, 5881, 128, 5, 5, 0, false⟩,
   ⟨5881, 6144, 128, 3, 3, 0, false⟩]
def pcp062_od4_s1_boxes : List OddFastBox :=
  pcp062_od4_s1_boxes_c0 ++ pcp062_od4_s1_boxes_c1 ++ pcp062_od4_s1_boxes_c2
private theorem pcp062_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      1409 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      790 128 (pcp062_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_59 <|
  hr
private theorem pcp062_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      4345 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      1409 128 (pcp062_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_119 <|
  hr
private theorem pcp062_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      4345 128 pcp062_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od4_s1_128 <|
  checkOddSegFast_nil (by decide)
theorem pcp062_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 4 48 1 6144 128
      790 128 pcp062_od4_s1_boxes = true :=
  pcp062_od4_s1_ok_s0 <|
  pcp062_od4_s1_ok_s1 <|
  pcp062_od4_s1_ok_last

theorem pcp062_od4_s1 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 4
        790 128 6144 128) :=
  pcp062_oddSeg 4 790 128 (by decide) 6144 128 (by decide)
    pcp062_od4_s1_boxes rfl pcp062_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
