/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od4_s0_0 :
    pcp105_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_1 :
    pcp105_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_2 :
    pcp105_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_3 :
    pcp105_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_4 :
    pcp105_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_5 :
    pcp105_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_6 :
    pcp105_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_7 :
    pcp105_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_8 :
    pcp105_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_9 :
    pcp105_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_10 :
    pcp105_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_11 :
    pcp105_odBoxOk 4
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_12 :
    pcp105_odBoxOk 4
      ⟨180, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_13 :
    pcp105_odBoxOk 4
      ⟨362, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_14 :
    pcp105_odBoxOk 4
      ⟨363, 364, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_15 :
    pcp105_odBoxOk 4
      ⟨728, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_16 :
    pcp105_odBoxOk 4
      ⟨1458, 1459, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s0_17 :
    pcp105_odBoxOk 4
      ⟨1459, 1460, 256, 49, 15, 2, false⟩ = true := by
  decide +kernel
def pcp105_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 13, 1, false⟩,
   ⟨362, 363, 64, 43, 12, 1, false⟩, ⟨363, 364, 64, 43, 13, 1, false⟩,
   ⟨728, 729, 128, 43, 13, 1, false⟩, ⟨1458, 1459, 256, 49, 14, 1, false⟩,
   ⟨1459, 1460, 256, 49, 15, 2, false⟩]
theorem pcp105_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 4 48 1 1460 256 80 16 pcp105_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od4_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 4
        80 16 1460 256) :=
  pcp105_oddSeg 4 80 16 (by decide) 1460 256 (by decide)
    pcp105_od4_s0_boxes rfl pcp105_od4_s0_ok

theorem pcp105_od4_s1_0 :
    pcp105_odBoxOk 4
      ⟨764, 765, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_1 :
    pcp105_odBoxOk 4
      ⟨765, 767, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_2 :
    pcp105_odBoxOk 4
      ⟨767, 771, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_3 :
    pcp105_odBoxOk 4
      ⟨771, 775, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_4 :
    pcp105_odBoxOk 4
      ⟨775, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_5 :
    pcp105_odBoxOk 4
      ⟨779, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_6 :
    pcp105_odBoxOk 4
      ⟨787, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_7 :
    pcp105_odBoxOk 4
      ⟨795, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_8 :
    pcp105_odBoxOk 4
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_9 :
    pcp105_odBoxOk 4
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_10 :
    pcp105_odBoxOk 4
      ⟨819, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_11 :
    pcp105_odBoxOk 4
      ⟨835, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_12 :
    pcp105_odBoxOk 4
      ⟨851, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_13 :
    pcp105_odBoxOk 4
      ⟨867, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_14 :
    pcp105_odBoxOk 4
      ⟨883, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_15 :
    pcp105_odBoxOk 4
      ⟨899, 915, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_16 :
    pcp105_odBoxOk 4
      ⟨915, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_17 :
    pcp105_odBoxOk 4
      ⟨931, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_18 :
    pcp105_odBoxOk 4
      ⟨963, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_19 :
    pcp105_odBoxOk 4
      ⟨995, 1027, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_20 :
    pcp105_odBoxOk 4
      ⟨1027, 1059, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_21 :
    pcp105_odBoxOk 4
      ⟨1059, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_22 :
    pcp105_odBoxOk 4
      ⟨1091, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_23 :
    pcp105_odBoxOk 4
      ⟨1123, 1155, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_24 :
    pcp105_odBoxOk 4
      ⟨1155, 1187, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_25 :
    pcp105_odBoxOk 4
      ⟨1187, 1219, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_26 :
    pcp105_odBoxOk 4
      ⟨1219, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_27 :
    pcp105_odBoxOk 4
      ⟨1283, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_28 :
    pcp105_odBoxOk 4
      ⟨1347, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_29 :
    pcp105_odBoxOk 4
      ⟨1411, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_30 :
    pcp105_odBoxOk 4
      ⟨1475, 1539, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_31 :
    pcp105_odBoxOk 4
      ⟨1539, 1603, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_32 :
    pcp105_odBoxOk 4
      ⟨1603, 1667, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_33 :
    pcp105_odBoxOk 4
      ⟨1667, 1731, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_34 :
    pcp105_odBoxOk 4
      ⟨1731, 1859, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_35 :
    pcp105_odBoxOk 4
      ⟨1859, 1987, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_36 :
    pcp105_odBoxOk 4
      ⟨1987, 2115, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_37 :
    pcp105_odBoxOk 4
      ⟨2115, 2243, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_38 :
    pcp105_odBoxOk 4
      ⟨2243, 2371, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_39 :
    pcp105_odBoxOk 4
      ⟨2371, 2499, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_40 :
    pcp105_odBoxOk 4
      ⟨2499, 2627, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_41 :
    pcp105_odBoxOk 4
      ⟨2627, 2883, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_42 :
    pcp105_odBoxOk 4
      ⟨2883, 3139, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_43 :
    pcp105_odBoxOk 4
      ⟨3139, 3395, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_44 :
    pcp105_odBoxOk 4
      ⟨3395, 3651, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_45 :
    pcp105_odBoxOk 4
      ⟨3651, 3907, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_46 :
    pcp105_odBoxOk 4
      ⟨3907, 4163, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_47 :
    pcp105_odBoxOk 4
      ⟨4163, 4419, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_48 :
    pcp105_odBoxOk 4
      ⟨4419, 4931, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_49 :
    pcp105_odBoxOk 4
      ⟨4931, 5443, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_50 :
    pcp105_odBoxOk 4
      ⟨5443, 5955, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od4_s1_51 :
    pcp105_odBoxOk 4
      ⟨5955, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp105_od4_s1_boxes : List OddFastBox :=
  [⟨764, 765, 128, 43, 15, 1, false⟩, ⟨765, 767, 128, 43, 13, 1, false⟩,
   ⟨767, 771, 128, 43, 13, 1, false⟩, ⟨771, 775, 128, 42, 11, 1, false⟩,
   ⟨775, 779, 128, 42, 11, 1, false⟩, ⟨779, 787, 128, 42, 13, 1, false⟩,
   ⟨787, 795, 128, 42, 11, 1, false⟩, ⟨795, 803, 128, 42, 10, 1, false⟩,
   ⟨803, 811, 128, 42, 9, 1, false⟩, ⟨811, 819, 128, 42, 9, 1, false⟩,
   ⟨819, 835, 128, 42, 11, 1, false⟩, ⟨835, 851, 128, 42, 9, 1, false⟩,
   ⟨851, 867, 128, 42, 9, 1, false⟩, ⟨867, 883, 128, 42, 8, 1, false⟩,
   ⟨883, 899, 128, 42, 8, 1, false⟩, ⟨899, 915, 128, 41, 7, 1, false⟩,
   ⟨915, 931, 128, 41, 7, 1, false⟩, ⟨931, 963, 128, 41, 10, 1, false⟩,
   ⟨963, 995, 128, 41, 8, 1, false⟩, ⟨995, 1027, 128, 41, 8, 1, false⟩,
   ⟨1027, 1059, 128, 40, 7, 1, false⟩, ⟨1059, 1091, 128, 40, 7, 1, false⟩,
   ⟨1091, 1123, 128, 40, 7, 1, false⟩, ⟨1123, 1155, 128, 40, 6, 1, false⟩,
   ⟨1155, 1187, 128, 39, 6, 1, false⟩, ⟨1187, 1219, 128, 39, 6, 1, false⟩,
   ⟨1219, 1283, 128, 39, 8, 1, false⟩, ⟨1283, 1347, 128, 38, 7, 1, false⟩,
   ⟨1347, 1411, 128, 38, 7, 1, false⟩, ⟨1411, 1475, 128, 37, 6, 1, false⟩,
   ⟨1475, 1539, 128, 37, 6, 1, false⟩, ⟨1539, 1603, 128, 36, 5, 1, false⟩,
   ⟨1603, 1667, 128, 36, 5, 1, false⟩, ⟨1667, 1731, 128, 35, 5, 1, false⟩,
   ⟨1731, 1859, 128, 35, 7, 1, false⟩, ⟨1859, 1987, 128, 34, 6, 1, false⟩,
   ⟨1987, 2115, 128, 33, 6, 1, false⟩, ⟨2115, 2243, 128, 32, 5, 1, false⟩,
   ⟨2243, 2371, 128, 31, 7, 0, false⟩, ⟨2371, 2499, 128, 30, 6, 0, false⟩,
   ⟨2499, 2627, 128, 29, 5, 0, false⟩, ⟨2627, 2883, 128, 28, 7, 1, false⟩,
   ⟨2883, 3139, 128, 26, 6, 0, false⟩, ⟨3139, 3395, 128, 24, 6, 0, false⟩,
   ⟨3395, 3651, 128, 22, 5, 0, false⟩, ⟨3651, 3907, 128, 20, 5, 0, false⟩,
   ⟨3907, 4163, 128, 18, 5, 0, false⟩, ⟨4163, 4419, 128, 16, 4, 0, false⟩,
   ⟨4419, 4931, 128, 14, 7, 0, false⟩, ⟨4931, 5443, 128, 10, 6, 0, false⟩,
   ⟨5443, 5955, 128, 6, 5, 0, false⟩, ⟨5955, 6144, 128, 2, 2, 0, false⟩]
theorem pcp105_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 4 48 1 6144 128 764 128 pcp105_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od4_s1_51 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od4_s1 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 4
        764 128 6144 128) :=
  pcp105_oddSeg 4 764 128 (by decide) 6144 128 (by decide)
    pcp105_od4_s1_boxes rfl pcp105_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
