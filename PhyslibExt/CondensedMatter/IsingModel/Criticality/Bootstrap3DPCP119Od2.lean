/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP119Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp119_od2_s0_0 :
    pcp119_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_1 :
    pcp119_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_2 :
    pcp119_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_3 :
    pcp119_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_4 :
    pcp119_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_5 :
    pcp119_odBoxOk 2
      ⟨207, 208, 64, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od2_s0_6 :
    pcp119_odBoxOk 2
      ⟨832, 833, 256, 51, 17, 5, true⟩ = true := by
  decide +kernel
def pcp119_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨207, 208, 64, 45, 14, 4, true⟩, ⟨832, 833, 256, 51, 17, 5, true⟩]
theorem pcp119_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 2 48 1 833 256 48 16 pcp119_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp119_od2_s0 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 2
        48 16 833 256) :=
  pcp119_oddSeg 2 48 16 (by decide) 833 256 (by decide)
    pcp119_od2_s0_boxes rfl pcp119_od2_s0_ok

theorem pcp119_od2_s1_0 :
    pcp119_odBoxOk 2
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_1 :
    pcp119_odBoxOk 2
      ⟨1159, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_2 :
    pcp119_odBoxOk 2
      ⟨1163, 1171, 256, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_3 :
    pcp119_odBoxOk 2
      ⟨1171, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_4 :
    pcp119_odBoxOk 2
      ⟨1179, 1187, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_5 :
    pcp119_odBoxOk 2
      ⟨1187, 1195, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_6 :
    pcp119_odBoxOk 2
      ⟨1195, 1203, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_7 :
    pcp119_odBoxOk 2
      ⟨1203, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_8 :
    pcp119_odBoxOk 2
      ⟨1219, 1235, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_9 :
    pcp119_odBoxOk 2
      ⟨1235, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_10 :
    pcp119_odBoxOk 2
      ⟨1251, 1267, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_11 :
    pcp119_odBoxOk 2
      ⟨1267, 1283, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_12 :
    pcp119_odBoxOk 2
      ⟨1283, 1299, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_13 :
    pcp119_odBoxOk 2
      ⟨1299, 1315, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_14 :
    pcp119_odBoxOk 2
      ⟨1315, 1331, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_15 :
    pcp119_odBoxOk 2
      ⟨1331, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_16 :
    pcp119_odBoxOk 2
      ⟨1363, 1395, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_17 :
    pcp119_odBoxOk 2
      ⟨1395, 1427, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_18 :
    pcp119_odBoxOk 2
      ⟨1427, 1459, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_19 :
    pcp119_odBoxOk 2
      ⟨1459, 1491, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_20 :
    pcp119_odBoxOk 2
      ⟨1491, 1523, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_21 :
    pcp119_odBoxOk 2
      ⟨1523, 1555, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_22 :
    pcp119_odBoxOk 2
      ⟨1555, 1587, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_23 :
    pcp119_odBoxOk 2
      ⟨1587, 1619, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_24 :
    pcp119_odBoxOk 2
      ⟨1619, 1683, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_25 :
    pcp119_odBoxOk 2
      ⟨1683, 1747, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_26 :
    pcp119_odBoxOk 2
      ⟨1747, 1811, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_27 :
    pcp119_odBoxOk 2
      ⟨1811, 1875, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_28 :
    pcp119_odBoxOk 2
      ⟨1875, 1939, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_29 :
    pcp119_odBoxOk 2
      ⟨1939, 2003, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_30 :
    pcp119_odBoxOk 2
      ⟨2003, 2067, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_31 :
    pcp119_odBoxOk 2
      ⟨2067, 2131, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_32 :
    pcp119_odBoxOk 2
      ⟨2131, 2195, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_33 :
    pcp119_odBoxOk 2
      ⟨2195, 2259, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_34 :
    pcp119_odBoxOk 2
      ⟨2259, 2323, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_35 :
    pcp119_odBoxOk 2
      ⟨2323, 2387, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_36 :
    pcp119_odBoxOk 2
      ⟨2387, 2451, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_37 :
    pcp119_odBoxOk 2
      ⟨2451, 2579, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_38 :
    pcp119_odBoxOk 2
      ⟨2579, 2707, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_39 :
    pcp119_odBoxOk 2
      ⟨2707, 2835, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_40 :
    pcp119_odBoxOk 2
      ⟨2835, 2963, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_41 :
    pcp119_odBoxOk 2
      ⟨2963, 3091, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_42 :
    pcp119_odBoxOk 2
      ⟨3091, 3219, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_43 :
    pcp119_odBoxOk 2
      ⟨3219, 3347, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_44 :
    pcp119_odBoxOk 2
      ⟨3347, 3475, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_45 :
    pcp119_odBoxOk 2
      ⟨3475, 3603, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_46 :
    pcp119_odBoxOk 2
      ⟨3603, 3731, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_47 :
    pcp119_odBoxOk 2
      ⟨3731, 3859, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_48 :
    pcp119_odBoxOk 2
      ⟨3859, 3987, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_49 :
    pcp119_odBoxOk 2
      ⟨3987, 4115, 256, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_50 :
    pcp119_odBoxOk 2
      ⟨4115, 4371, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_51 :
    pcp119_odBoxOk 2
      ⟨4371, 4627, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_52 :
    pcp119_odBoxOk 2
      ⟨4627, 4883, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_53 :
    pcp119_odBoxOk 2
      ⟨4883, 5139, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_54 :
    pcp119_odBoxOk 2
      ⟨5139, 5395, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_55 :
    pcp119_odBoxOk 2
      ⟨5395, 5651, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_56 :
    pcp119_odBoxOk 2
      ⟨5651, 5907, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_57 :
    pcp119_odBoxOk 2
      ⟨5907, 6163, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_58 :
    pcp119_odBoxOk 2
      ⟨6163, 6419, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_59 :
    pcp119_odBoxOk 2
      ⟨6419, 6675, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_60 :
    pcp119_odBoxOk 2
      ⟨6675, 6931, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_61 :
    pcp119_odBoxOk 2
      ⟨6931, 7443, 256, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_62 :
    pcp119_odBoxOk 2
      ⟨7443, 7955, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_63 :
    pcp119_odBoxOk 2
      ⟨7955, 8467, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_64 :
    pcp119_odBoxOk 2
      ⟨8467, 8979, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_65 :
    pcp119_odBoxOk 2
      ⟨8979, 9491, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_66 :
    pcp119_odBoxOk 2
      ⟨9491, 10003, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_67 :
    pcp119_odBoxOk 2
      ⟨10003, 10515, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_68 :
    pcp119_odBoxOk 2
      ⟨10515, 11027, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_69 :
    pcp119_odBoxOk 2
      ⟨11027, 11539, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od2_s1_70 :
    pcp119_odBoxOk 2
      ⟨11539, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp119_od2_s1_boxes : List OddFastBox :=
  [⟨1157, 1159, 256, 44, 14, 1, false⟩, ⟨1159, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1171, 256, 44, 14, 2, false⟩, ⟨1171, 1179, 256, 44, 13, 1, false⟩,
   ⟨1179, 1187, 256, 44, 12, 1, false⟩, ⟨1187, 1195, 256, 44, 11, 1, false⟩,
   ⟨1195, 1203, 256, 44, 11, 1, false⟩, ⟨1203, 1219, 256, 44, 13, 1, false⟩,
   ⟨1219, 1235, 256, 44, 11, 1, false⟩, ⟨1235, 1251, 256, 44, 11, 1, false⟩,
   ⟨1251, 1267, 256, 44, 10, 1, false⟩, ⟨1267, 1283, 256, 44, 10, 1, false⟩,
   ⟨1283, 1299, 256, 43, 9, 1, false⟩, ⟨1299, 1315, 256, 43, 9, 1, false⟩,
   ⟨1315, 1331, 256, 43, 9, 1, false⟩, ⟨1331, 1363, 256, 43, 11, 1, false⟩,
   ⟨1363, 1395, 256, 43, 9, 1, false⟩, ⟨1395, 1427, 256, 43, 9, 1, false⟩,
   ⟨1427, 1459, 256, 43, 9, 1, false⟩, ⟨1459, 1491, 256, 43, 8, 1, false⟩,
   ⟨1491, 1523, 256, 43, 8, 1, false⟩, ⟨1523, 1555, 256, 43, 7, 1, false⟩,
   ⟨1555, 1587, 256, 42, 7, 1, false⟩, ⟨1587, 1619, 256, 42, 7, 1, false⟩,
   ⟨1619, 1683, 256, 42, 9, 1, false⟩, ⟨1683, 1747, 256, 42, 8, 1, false⟩,
   ⟨1747, 1811, 256, 42, 8, 1, false⟩, ⟨1811, 1875, 256, 41, 7, 1, false⟩,
   ⟨1875, 1939, 256, 41, 7, 1, false⟩, ⟨1939, 2003, 256, 41, 7, 1, false⟩,
   ⟨2003, 2067, 256, 41, 7, 1, false⟩, ⟨2067, 2131, 256, 40, 6, 1, false⟩,
   ⟨2131, 2195, 256, 40, 6, 1, false⟩, ⟨2195, 2259, 256, 40, 6, 1, false⟩,
   ⟨2259, 2323, 256, 40, 5, 1, false⟩, ⟨2323, 2387, 256, 39, 5, 1, false⟩,
   ⟨2387, 2451, 256, 39, 5, 1, false⟩, ⟨2451, 2579, 256, 39, 9, 1, false⟩,
   ⟨2579, 2707, 256, 38, 7, 1, false⟩, ⟨2707, 2835, 256, 38, 7, 1, false⟩,
   ⟨2835, 2963, 256, 37, 6, 1, false⟩, ⟨2963, 3091, 256, 37, 6, 1, false⟩,
   ⟨3091, 3219, 256, 36, 5, 1, false⟩, ⟨3219, 3347, 256, 36, 5, 1, false⟩,
   ⟨3347, 3475, 256, 35, 5, 1, false⟩, ⟨3475, 3603, 256, 35, 5, 1, false⟩,
   ⟨3603, 3731, 256, 34, 5, 1, false⟩, ⟨3731, 3859, 256, 34, 5, 1, false⟩,
   ⟨3859, 3987, 256, 33, 5, 1, false⟩, ⟨3987, 4115, 256, 33, 4, 1, false⟩,
   ⟨4115, 4371, 256, 32, 8, 1, false⟩, ⟨4371, 4627, 256, 31, 6, 1, false⟩,
   ⟨4627, 4883, 256, 30, 5, 1, false⟩, ⟨4883, 5139, 256, 29, 5, 1, false⟩,
   ⟨5139, 5395, 256, 28, 6, 0, false⟩, ⟨5395, 5651, 256, 27, 5, 0, false⟩,
   ⟨5651, 5907, 256, 26, 5, 0, false⟩, ⟨5907, 6163, 256, 25, 5, 0, false⟩,
   ⟨6163, 6419, 256, 24, 4, 0, false⟩, ⟨6419, 6675, 256, 23, 4, 0, false⟩,
   ⟨6675, 6931, 256, 22, 4, 0, false⟩, ⟨6931, 7443, 256, 21, 7, 1, false⟩,
   ⟨7443, 7955, 256, 19, 6, 0, false⟩, ⟨7955, 8467, 256, 17, 5, 0, false⟩,
   ⟨8467, 8979, 256, 15, 5, 0, false⟩, ⟨8979, 9491, 256, 13, 5, 0, false⟩,
   ⟨9491, 10003, 256, 11, 5, 0, false⟩, ⟨10003, 10515, 256, 9, 4, 0, false⟩,
   ⟨10515, 11027, 256, 7, 4, 0, false⟩, ⟨11027, 11539, 256, 5, 4, 0, false⟩,
   ⟨11539, 12288, 256, 3, 3, 0, false⟩]
theorem pcp119_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 2 48 1 12288 256 1157 256 pcp119_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od2_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp119_od2_s1 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 2
        1157 256 12288 256) :=
  pcp119_oddSeg 2 1157 256 (by decide) 12288 256 (by decide)
    pcp119_od2_s1_boxes rfl pcp119_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
