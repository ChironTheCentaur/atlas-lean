/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 4 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od4_s0_0 :
    pcp089_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_1 :
    pcp089_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_2 :
    pcp089_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_3 :
    pcp089_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_4 :
    pcp089_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_5 :
    pcp089_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_6 :
    pcp089_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_7 :
    pcp089_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_8 :
    pcp089_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_9 :
    pcp089_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_10 :
    pcp089_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_11 :
    pcp089_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_12 :
    pcp089_odBoxOk 4
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_13 :
    pcp089_odBoxOk 4
      ⟨181, 182, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_14 :
    pcp089_odBoxOk 4
      ⟨364, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_15 :
    pcp089_odBoxOk 4
      ⟨365, 366, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_16 :
    pcp089_odBoxOk 4
      ⟨1464, 1465, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_17 :
    pcp089_odBoxOk 4
      ⟨2930, 2931, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s0_18 :
    pcp089_odBoxOk 4
      ⟨2931, 2932, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp089_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 12, 1, false⟩,
   ⟨181, 182, 32, 43, 13, 1, false⟩, ⟨364, 365, 64, 43, 12, 1, false⟩,
   ⟨365, 366, 64, 43, 14, 1, false⟩, ⟨1464, 1465, 256, 49, 14, 1, false⟩,
   ⟨2930, 2931, 512, 49, 15, 1, false⟩, ⟨2931, 2932, 512, 49, 17, 2, false⟩]
theorem pcp089_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 4 48 1 2932 512 80 16 pcp089_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od4_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 4
        80 16 2932 512) :=
  pcp089_oddSeg 4 80 16 (by decide) 2932 512 (by decide)
    pcp089_od4_s0_boxes rfl pcp089_od4_s0_ok

theorem pcp089_od4_s1_0 :
    pcp089_odBoxOk 4
      ⟨1542, 1543, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_1 :
    pcp089_odBoxOk 4
      ⟨1543, 1545, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_2 :
    pcp089_odBoxOk 4
      ⟨1545, 1549, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_3 :
    pcp089_odBoxOk 4
      ⟨1549, 1557, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_4 :
    pcp089_odBoxOk 4
      ⟨1557, 1565, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_5 :
    pcp089_odBoxOk 4
      ⟨1565, 1573, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_6 :
    pcp089_odBoxOk 4
      ⟨1573, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_7 :
    pcp089_odBoxOk 4
      ⟨1589, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_8 :
    pcp089_odBoxOk 4
      ⟨1605, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_9 :
    pcp089_odBoxOk 4
      ⟨1621, 1637, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_10 :
    pcp089_odBoxOk 4
      ⟨1637, 1653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_11 :
    pcp089_odBoxOk 4
      ⟨1653, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_12 :
    pcp089_odBoxOk 4
      ⟨1685, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_13 :
    pcp089_odBoxOk 4
      ⟨1717, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_14 :
    pcp089_odBoxOk 4
      ⟨1749, 1781, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_15 :
    pcp089_odBoxOk 4
      ⟨1781, 1813, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_16 :
    pcp089_odBoxOk 4
      ⟨1813, 1845, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_17 :
    pcp089_odBoxOk 4
      ⟨1845, 1877, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_18 :
    pcp089_odBoxOk 4
      ⟨1877, 1941, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_19 :
    pcp089_odBoxOk 4
      ⟨1941, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_20 :
    pcp089_odBoxOk 4
      ⟨2005, 2069, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_21 :
    pcp089_odBoxOk 4
      ⟨2069, 2133, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_22 :
    pcp089_odBoxOk 4
      ⟨2133, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_23 :
    pcp089_odBoxOk 4
      ⟨2197, 2261, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_24 :
    pcp089_odBoxOk 4
      ⟨2261, 2325, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_25 :
    pcp089_odBoxOk 4
      ⟨2325, 2389, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_26 :
    pcp089_odBoxOk 4
      ⟨2389, 2453, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_27 :
    pcp089_odBoxOk 4
      ⟨2453, 2581, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_28 :
    pcp089_odBoxOk 4
      ⟨2581, 2709, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_29 :
    pcp089_odBoxOk 4
      ⟨2709, 2837, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_30 :
    pcp089_odBoxOk 4
      ⟨2837, 2965, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_31 :
    pcp089_odBoxOk 4
      ⟨2965, 3093, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_32 :
    pcp089_odBoxOk 4
      ⟨3093, 3221, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_33 :
    pcp089_odBoxOk 4
      ⟨3221, 3349, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_34 :
    pcp089_odBoxOk 4
      ⟨3349, 3477, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_35 :
    pcp089_odBoxOk 4
      ⟨3477, 3733, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_36 :
    pcp089_odBoxOk 4
      ⟨3733, 3989, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_37 :
    pcp089_odBoxOk 4
      ⟨3989, 4245, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_38 :
    pcp089_odBoxOk 4
      ⟨4245, 4501, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_39 :
    pcp089_odBoxOk 4
      ⟨4501, 4757, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_40 :
    pcp089_odBoxOk 4
      ⟨4757, 5013, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_41 :
    pcp089_odBoxOk 4
      ⟨5013, 5269, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_42 :
    pcp089_odBoxOk 4
      ⟨5269, 5781, 256, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_43 :
    pcp089_odBoxOk 4
      ⟨5781, 6293, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_44 :
    pcp089_odBoxOk 4
      ⟨6293, 6805, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_45 :
    pcp089_odBoxOk 4
      ⟨6805, 7317, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_46 :
    pcp089_odBoxOk 4
      ⟨7317, 7829, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_47 :
    pcp089_odBoxOk 4
      ⟨7829, 8341, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_48 :
    pcp089_odBoxOk 4
      ⟨8341, 8853, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_49 :
    pcp089_odBoxOk 4
      ⟨8853, 9877, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_50 :
    pcp089_odBoxOk 4
      ⟨9877, 10901, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_51 :
    pcp089_odBoxOk 4
      ⟨10901, 11925, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od4_s1_52 :
    pcp089_odBoxOk 4
      ⟨11925, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od4_s1_boxes : List OddFastBox :=
  [⟨1542, 1543, 256, 48, 13, 1, false⟩, ⟨1543, 1545, 256, 42, 13, 1, false⟩,
   ⟨1545, 1549, 256, 42, 12, 1, false⟩, ⟨1549, 1557, 256, 42, 13, 1, false⟩,
   ⟨1557, 1565, 256, 42, 11, 1, false⟩, ⟨1565, 1573, 256, 42, 11, 1, false⟩,
   ⟨1573, 1589, 256, 42, 12, 1, false⟩, ⟨1589, 1605, 256, 42, 10, 1, false⟩,
   ⟨1605, 1621, 256, 42, 10, 1, false⟩, ⟨1621, 1637, 256, 42, 9, 1, false⟩,
   ⟨1637, 1653, 256, 42, 9, 1, false⟩, ⟨1653, 1685, 256, 42, 11, 1, false⟩,
   ⟨1685, 1717, 256, 42, 9, 1, false⟩, ⟨1717, 1749, 256, 42, 9, 1, false⟩,
   ⟨1749, 1781, 256, 42, 8, 1, false⟩, ⟨1781, 1813, 256, 42, 8, 1, false⟩,
   ⟨1813, 1845, 256, 41, 7, 1, false⟩, ⟨1845, 1877, 256, 41, 7, 1, false⟩,
   ⟨1877, 1941, 256, 41, 10, 1, false⟩, ⟨1941, 2005, 256, 41, 8, 1, false⟩,
   ⟨2005, 2069, 256, 41, 8, 1, false⟩, ⟨2069, 2133, 256, 40, 7, 1, false⟩,
   ⟨2133, 2197, 256, 40, 7, 1, false⟩, ⟨2197, 2261, 256, 40, 7, 1, false⟩,
   ⟨2261, 2325, 256, 40, 6, 1, false⟩, ⟨2325, 2389, 256, 39, 6, 1, false⟩,
   ⟨2389, 2453, 256, 39, 6, 1, false⟩, ⟨2453, 2581, 256, 39, 8, 1, false⟩,
   ⟨2581, 2709, 256, 38, 7, 1, false⟩, ⟨2709, 2837, 256, 38, 7, 1, false⟩,
   ⟨2837, 2965, 256, 37, 6, 1, false⟩, ⟨2965, 3093, 256, 37, 6, 1, false⟩,
   ⟨3093, 3221, 256, 36, 5, 1, false⟩, ⟨3221, 3349, 256, 36, 5, 1, false⟩,
   ⟨3349, 3477, 256, 35, 5, 1, false⟩, ⟨3477, 3733, 256, 35, 7, 1, false⟩,
   ⟨3733, 3989, 256, 34, 6, 1, false⟩, ⟨3989, 4245, 256, 33, 6, 1, false⟩,
   ⟨4245, 4501, 256, 32, 5, 1, false⟩, ⟨4501, 4757, 256, 31, 6, 0, false⟩,
   ⟨4757, 5013, 256, 30, 6, 0, false⟩, ⟨5013, 5269, 256, 29, 5, 0, false⟩,
   ⟨5269, 5781, 256, 28, 7, 1, false⟩, ⟨5781, 6293, 256, 26, 6, 0, false⟩,
   ⟨6293, 6805, 256, 24, 6, 0, false⟩, ⟨6805, 7317, 256, 22, 5, 0, false⟩,
   ⟨7317, 7829, 256, 20, 5, 0, false⟩, ⟨7829, 8341, 256, 18, 5, 0, false⟩,
   ⟨8341, 8853, 256, 16, 4, 0, false⟩, ⟨8853, 9877, 256, 14, 7, 0, false⟩,
   ⟨9877, 10901, 256, 10, 6, 0, false⟩, ⟨10901, 11925, 256, 6, 5, 0, false⟩,
   ⟨11925, 12288, 256, 2, 2, 0, false⟩]
theorem pcp089_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 4 48 1 12288 256 1542 256 pcp089_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od4_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od4_s1 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 4
        1542 256 12288 256) :=
  pcp089_oddSeg 4 1542 256 (by decide) 12288 256 (by decide)
    pcp089_od4_s1_boxes rfl pcp089_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
