/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od4_s0_0 :
    pcp020_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_1 :
    pcp020_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_2 :
    pcp020_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_3 :
    pcp020_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_4 :
    pcp020_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_5 :
    pcp020_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_6 :
    pcp020_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_7 :
    pcp020_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_8 :
    pcp020_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_9 :
    pcp020_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_10 :
    pcp020_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_11 :
    pcp020_odBoxOk 4
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_12 :
    pcp020_odBoxOk 4
      ⟨180, 181, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_13 :
    pcp020_odBoxOk 4
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_14 :
    pcp020_odBoxOk 4
      ⟨726, 727, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s0_15 :
    pcp020_odBoxOk 4
      ⟨1454, 1455, 256, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp020_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 15, 1, false⟩,
   ⟨362, 363, 64, 43, 13, 1, false⟩, ⟨726, 727, 128, 43, 14, 1, false⟩,
   ⟨1454, 1455, 256, 49, 17, 1, false⟩]
theorem pcp020_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 4 48 1 1455 256 80 16 pcp020_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od4_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 4
        80 16 1455 256) :=
  pcp020_oddSeg 4 80 16 (by decide) 1455 256 (by decide)
    pcp020_od4_s0_boxes rfl pcp020_od4_s0_ok

theorem pcp020_od4_s1_0 :
    pcp020_odBoxOk 4
      ⟨1571, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_1 :
    pcp020_odBoxOk 4
      ⟨1573, 1577, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_2 :
    pcp020_odBoxOk 4
      ⟨1577, 1585, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_3 :
    pcp020_odBoxOk 4
      ⟨1585, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_4 :
    pcp020_odBoxOk 4
      ⟨1593, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_5 :
    pcp020_odBoxOk 4
      ⟨1609, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_6 :
    pcp020_odBoxOk 4
      ⟨1625, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_7 :
    pcp020_odBoxOk 4
      ⟨1641, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_8 :
    pcp020_odBoxOk 4
      ⟨1657, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_9 :
    pcp020_odBoxOk 4
      ⟨1673, 1705, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_10 :
    pcp020_odBoxOk 4
      ⟨1705, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_11 :
    pcp020_odBoxOk 4
      ⟨1737, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_12 :
    pcp020_odBoxOk 4
      ⟨1769, 1801, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_13 :
    pcp020_odBoxOk 4
      ⟨1801, 1833, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_14 :
    pcp020_odBoxOk 4
      ⟨1833, 1865, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_15 :
    pcp020_odBoxOk 4
      ⟨1865, 1897, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_16 :
    pcp020_odBoxOk 4
      ⟨1897, 1961, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_17 :
    pcp020_odBoxOk 4
      ⟨1961, 2025, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_18 :
    pcp020_odBoxOk 4
      ⟨2025, 2089, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_19 :
    pcp020_odBoxOk 4
      ⟨2089, 2153, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_20 :
    pcp020_odBoxOk 4
      ⟨2153, 2217, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_21 :
    pcp020_odBoxOk 4
      ⟨2217, 2281, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_22 :
    pcp020_odBoxOk 4
      ⟨2281, 2345, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_23 :
    pcp020_odBoxOk 4
      ⟨2345, 2409, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_24 :
    pcp020_odBoxOk 4
      ⟨2409, 2473, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_25 :
    pcp020_odBoxOk 4
      ⟨2473, 2601, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_26 :
    pcp020_odBoxOk 4
      ⟨2601, 2729, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_27 :
    pcp020_odBoxOk 4
      ⟨2729, 2857, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_28 :
    pcp020_odBoxOk 4
      ⟨2857, 2985, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_29 :
    pcp020_odBoxOk 4
      ⟨2985, 3113, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_30 :
    pcp020_odBoxOk 4
      ⟨3113, 3241, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_31 :
    pcp020_odBoxOk 4
      ⟨3241, 3369, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_32 :
    pcp020_odBoxOk 4
      ⟨3369, 3497, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_33 :
    pcp020_odBoxOk 4
      ⟨3497, 3753, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_34 :
    pcp020_odBoxOk 4
      ⟨3753, 4009, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_35 :
    pcp020_odBoxOk 4
      ⟨4009, 4265, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_36 :
    pcp020_odBoxOk 4
      ⟨4265, 4521, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_37 :
    pcp020_odBoxOk 4
      ⟨4521, 4777, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_38 :
    pcp020_odBoxOk 4
      ⟨4777, 5033, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_39 :
    pcp020_odBoxOk 4
      ⟨5033, 5289, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_40 :
    pcp020_odBoxOk 4
      ⟨5289, 5801, 256, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_41 :
    pcp020_odBoxOk 4
      ⟨5801, 6313, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_42 :
    pcp020_odBoxOk 4
      ⟨6313, 6825, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_43 :
    pcp020_odBoxOk 4
      ⟨6825, 7337, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_44 :
    pcp020_odBoxOk 4
      ⟨7337, 7849, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_45 :
    pcp020_odBoxOk 4
      ⟨7849, 8361, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_46 :
    pcp020_odBoxOk 4
      ⟨8361, 8873, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_47 :
    pcp020_odBoxOk 4
      ⟨8873, 9897, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_48 :
    pcp020_odBoxOk 4
      ⟨9897, 10921, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_49 :
    pcp020_odBoxOk 4
      ⟨10921, 11945, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od4_s1_50 :
    pcp020_odBoxOk 4
      ⟨11945, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od4_s1_boxes : List OddFastBox :=
  [⟨1571, 1573, 256, 42, 12, 1, false⟩, ⟨1573, 1577, 256, 42, 12, 1, false⟩,
   ⟨1577, 1585, 256, 42, 11, 1, false⟩, ⟨1585, 1593, 256, 42, 11, 1, false⟩,
   ⟨1593, 1609, 256, 42, 12, 1, false⟩, ⟨1609, 1625, 256, 42, 10, 1, false⟩,
   ⟨1625, 1641, 256, 42, 10, 1, false⟩, ⟨1641, 1657, 256, 42, 9, 1, false⟩,
   ⟨1657, 1673, 256, 42, 9, 1, false⟩, ⟨1673, 1705, 256, 42, 11, 1, false⟩,
   ⟨1705, 1737, 256, 42, 9, 1, false⟩, ⟨1737, 1769, 256, 42, 9, 1, false⟩,
   ⟨1769, 1801, 256, 42, 8, 1, false⟩, ⟨1801, 1833, 256, 41, 8, 1, false⟩,
   ⟨1833, 1865, 256, 41, 7, 1, false⟩, ⟨1865, 1897, 256, 41, 7, 1, false⟩,
   ⟨1897, 1961, 256, 41, 10, 1, false⟩, ⟨1961, 2025, 256, 41, 8, 1, false⟩,
   ⟨2025, 2089, 256, 41, 8, 1, false⟩, ⟨2089, 2153, 256, 40, 7, 1, false⟩,
   ⟨2153, 2217, 256, 40, 7, 1, false⟩, ⟨2217, 2281, 256, 40, 7, 1, false⟩,
   ⟨2281, 2345, 256, 40, 6, 1, false⟩, ⟨2345, 2409, 256, 39, 6, 1, false⟩,
   ⟨2409, 2473, 256, 39, 6, 1, false⟩, ⟨2473, 2601, 256, 39, 8, 1, false⟩,
   ⟨2601, 2729, 256, 38, 7, 1, false⟩, ⟨2729, 2857, 256, 38, 7, 1, false⟩,
   ⟨2857, 2985, 256, 37, 6, 1, false⟩, ⟨2985, 3113, 256, 37, 6, 1, false⟩,
   ⟨3113, 3241, 256, 36, 5, 1, false⟩, ⟨3241, 3369, 256, 36, 5, 1, false⟩,
   ⟨3369, 3497, 256, 35, 5, 1, false⟩, ⟨3497, 3753, 256, 35, 7, 1, false⟩,
   ⟨3753, 4009, 256, 34, 6, 1, false⟩, ⟨4009, 4265, 256, 33, 6, 1, false⟩,
   ⟨4265, 4521, 256, 32, 5, 1, false⟩, ⟨4521, 4777, 256, 31, 7, 0, false⟩,
   ⟨4777, 5033, 256, 30, 6, 0, false⟩, ⟨5033, 5289, 256, 29, 5, 0, false⟩,
   ⟨5289, 5801, 256, 28, 7, 1, false⟩, ⟨5801, 6313, 256, 26, 6, 0, false⟩,
   ⟨6313, 6825, 256, 24, 6, 0, false⟩, ⟨6825, 7337, 256, 22, 5, 0, false⟩,
   ⟨7337, 7849, 256, 20, 5, 0, false⟩, ⟨7849, 8361, 256, 18, 5, 0, false⟩,
   ⟨8361, 8873, 256, 16, 4, 0, false⟩, ⟨8873, 9897, 256, 14, 7, 0, false⟩,
   ⟨9897, 10921, 256, 10, 6, 0, false⟩, ⟨10921, 11945, 256, 6, 5, 0, false⟩,
   ⟨11945, 12288, 256, 2, 2, 0, false⟩]
theorem pcp020_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 4 48 1 12288 256 1571 256 pcp020_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od4_s1_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od4_s1 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 4
        1571 256 12288 256) :=
  pcp020_oddSeg 4 1571 256 (by decide) 12288 256 (by decide)
    pcp020_od4_s1_boxes rfl pcp020_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
