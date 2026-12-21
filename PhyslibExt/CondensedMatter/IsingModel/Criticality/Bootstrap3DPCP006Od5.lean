/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od5_s0_0 :
    pcp006_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_1 :
    pcp006_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_2 :
    pcp006_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_3 :
    pcp006_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_4 :
    pcp006_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_5 :
    pcp006_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_6 :
    pcp006_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_7 :
    pcp006_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_8 :
    pcp006_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_9 :
    pcp006_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_10 :
    pcp006_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_11 :
    pcp006_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_12 :
    pcp006_odBoxOk 5
      ⟨410, 411, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_13 :
    pcp006_odBoxOk 5
      ⟨822, 823, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_14 :
    pcp006_odBoxOk 5
      ⟨1646, 1647, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od5_s0_15 :
    pcp006_odBoxOk 5
      ⟨1647, 1648, 256, 48, 17, 5, true⟩ = true := by
  decide +kernel
def pcp006_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 12, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨202, 203, 32, 42, 13, 1, true⟩, ⟨406, 407, 64, 42, 12, 1, true⟩,
   ⟨407, 408, 64, 42, 12, 1, true⟩, ⟨408, 409, 64, 42, 13, 1, true⟩,
   ⟨409, 410, 64, 42, 14, 1, true⟩, ⟨410, 411, 64, 42, 16, 4, true⟩,
   ⟨822, 823, 128, 42, 14, 4, true⟩, ⟨1646, 1647, 256, 48, 14, 4, true⟩,
   ⟨1647, 1648, 256, 48, 17, 5, true⟩]
theorem pcp006_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 1648 256 96 16 pcp006_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od5_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 5
        96 16 1648 256) :=
  pcp006_oddSeg 5 96 16 (by decide) 1648 256 (by decide)
    pcp006_od5_s0_boxes rfl pcp006_od5_s0_ok

theorem pcp006_od5_s1_0 :
    pcp006_odBoxOk 5
      ⟨1700, 1701, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_1 :
    pcp006_odBoxOk 5
      ⟨1701, 1702, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_2 :
    pcp006_odBoxOk 5
      ⟨1702, 1703, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_3 :
    pcp006_odBoxOk 5
      ⟨1703, 1705, 256, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_4 :
    pcp006_odBoxOk 5
      ⟨1705, 1707, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_5 :
    pcp006_odBoxOk 5
      ⟨1707, 1709, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_6 :
    pcp006_odBoxOk 5
      ⟨1709, 1711, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_7 :
    pcp006_odBoxOk 5
      ⟨1711, 1713, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_8 :
    pcp006_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_9 :
    pcp006_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_10 :
    pcp006_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_11 :
    pcp006_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_12 :
    pcp006_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_13 :
    pcp006_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_14 :
    pcp006_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_15 :
    pcp006_odBoxOk 5
      ⟨1727, 1729, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_16 :
    pcp006_odBoxOk 5
      ⟨1729, 1731, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_17 :
    pcp006_odBoxOk 5
      ⟨1731, 1733, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_18 :
    pcp006_odBoxOk 5
      ⟨1733, 1735, 256, 42, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_19 :
    pcp006_odBoxOk 5
      ⟨1735, 1736, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_20 :
    pcp006_odBoxOk 5
      ⟨1736, 1737, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_21 :
    pcp006_odBoxOk 5
      ⟨1737, 1738, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_22 :
    pcp006_odBoxOk 5
      ⟨1738, 1739, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_23 :
    pcp006_odBoxOk 5
      ⟨3478, 3479, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s1_24 :
    pcp006_odBoxOk 5
      ⟨6958, 6959, 1024, 48, 21, 1, false⟩ = true := by
  decide +kernel
def pcp006_od5_s1_boxes : List OddFastBox :=
  [⟨1700, 1701, 256, 48, 16, 1, false⟩, ⟨1701, 1702, 256, 48, 16, 1, false⟩,
   ⟨1702, 1703, 256, 48, 15, 1, false⟩, ⟨1703, 1705, 256, 42, 17, 2, false⟩,
   ⟨1705, 1707, 256, 42, 16, 1, false⟩, ⟨1707, 1709, 256, 42, 15, 1, false⟩,
   ⟨1709, 1711, 256, 42, 15, 1, false⟩, ⟨1711, 1713, 256, 42, 14, 1, false⟩,
   ⟨1713, 1715, 256, 42, 14, 1, false⟩, ⟨1715, 1717, 256, 42, 14, 1, false⟩,
   ⟨1717, 1719, 256, 42, 14, 1, false⟩, ⟨1719, 1721, 256, 42, 14, 1, false⟩,
   ⟨1721, 1723, 256, 42, 14, 1, false⟩, ⟨1723, 1725, 256, 42, 14, 1, false⟩,
   ⟨1725, 1727, 256, 42, 14, 1, false⟩, ⟨1727, 1729, 256, 42, 15, 1, false⟩,
   ⟨1729, 1731, 256, 42, 15, 1, false⟩, ⟨1731, 1733, 256, 42, 16, 1, false⟩,
   ⟨1733, 1735, 256, 42, 18, 1, false⟩, ⟨1735, 1736, 256, 48, 15, 1, false⟩,
   ⟨1736, 1737, 256, 48, 15, 1, false⟩, ⟨1737, 1738, 256, 48, 16, 1, false⟩,
   ⟨1738, 1739, 256, 48, 18, 1, false⟩, ⟨3478, 3479, 512, 48, 18, 1, false⟩,
   ⟨6958, 6959, 1024, 48, 21, 1, false⟩]
theorem pcp006_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 6959 1024 1700 256 pcp006_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s1_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od5_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 5
        1700 256 6959 1024) :=
  pcp006_oddSeg 5 1700 256 (by decide) 6959 1024 (by decide)
    pcp006_od5_s1_boxes rfl pcp006_od5_s1_ok

theorem pcp006_od5_s2_0 :
    pcp006_odBoxOk 5
      ⟨7215, 7217, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_1 :
    pcp006_odBoxOk 5
      ⟨7217, 7221, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_2 :
    pcp006_odBoxOk 5
      ⟨7221, 7229, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_3 :
    pcp006_odBoxOk 5
      ⟨7229, 7245, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_4 :
    pcp006_odBoxOk 5
      ⟨7245, 7261, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_5 :
    pcp006_odBoxOk 5
      ⟨7261, 7277, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_6 :
    pcp006_odBoxOk 5
      ⟨7277, 7293, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_7 :
    pcp006_odBoxOk 5
      ⟨7293, 7309, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_8 :
    pcp006_odBoxOk 5
      ⟨7309, 7325, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_9 :
    pcp006_odBoxOk 5
      ⟨7325, 7357, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_10 :
    pcp006_odBoxOk 5
      ⟨7357, 7389, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_11 :
    pcp006_odBoxOk 5
      ⟨7389, 7421, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_12 :
    pcp006_odBoxOk 5
      ⟨7421, 7453, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_13 :
    pcp006_odBoxOk 5
      ⟨7453, 7485, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_14 :
    pcp006_odBoxOk 5
      ⟨7485, 7517, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_15 :
    pcp006_odBoxOk 5
      ⟨7517, 7549, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_16 :
    pcp006_odBoxOk 5
      ⟨7549, 7581, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_17 :
    pcp006_odBoxOk 5
      ⟨7581, 7645, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_18 :
    pcp006_odBoxOk 5
      ⟨7645, 7709, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_19 :
    pcp006_odBoxOk 5
      ⟨7709, 7773, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_20 :
    pcp006_odBoxOk 5
      ⟨7773, 7837, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_21 :
    pcp006_odBoxOk 5
      ⟨7837, 7901, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_22 :
    pcp006_odBoxOk 5
      ⟨7901, 7965, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_23 :
    pcp006_odBoxOk 5
      ⟨7965, 8029, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_24 :
    pcp006_odBoxOk 5
      ⟨8029, 8093, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_25 :
    pcp006_odBoxOk 5
      ⟨8093, 8221, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_26 :
    pcp006_odBoxOk 5
      ⟨8221, 8349, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_27 :
    pcp006_odBoxOk 5
      ⟨8349, 8477, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_28 :
    pcp006_odBoxOk 5
      ⟨8477, 8605, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_29 :
    pcp006_odBoxOk 5
      ⟨8605, 8733, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_30 :
    pcp006_odBoxOk 5
      ⟨8733, 8861, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_31 :
    pcp006_odBoxOk 5
      ⟨8861, 8989, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_32 :
    pcp006_odBoxOk 5
      ⟨8989, 9117, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_33 :
    pcp006_odBoxOk 5
      ⟨9117, 9245, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_34 :
    pcp006_odBoxOk 5
      ⟨9245, 9501, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_35 :
    pcp006_odBoxOk 5
      ⟨9501, 9757, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_36 :
    pcp006_odBoxOk 5
      ⟨9757, 10013, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_37 :
    pcp006_odBoxOk 5
      ⟨10013, 10269, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_38 :
    pcp006_odBoxOk 5
      ⟨10269, 10525, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_39 :
    pcp006_odBoxOk 5
      ⟨10525, 10781, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_40 :
    pcp006_odBoxOk 5
      ⟨10781, 11037, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_41 :
    pcp006_odBoxOk 5
      ⟨11037, 11293, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_42 :
    pcp006_odBoxOk 5
      ⟨11293, 11549, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_43 :
    pcp006_odBoxOk 5
      ⟨11549, 11805, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_44 :
    pcp006_odBoxOk 5
      ⟨11805, 12061, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_45 :
    pcp006_odBoxOk 5
      ⟨12061, 12317, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_46 :
    pcp006_odBoxOk 5
      ⟨12317, 12829, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_47 :
    pcp006_odBoxOk 5
      ⟨12829, 13341, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_48 :
    pcp006_odBoxOk 5
      ⟨13341, 13853, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_49 :
    pcp006_odBoxOk 5
      ⟨13853, 14365, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_50 :
    pcp006_odBoxOk 5
      ⟨14365, 14877, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_51 :
    pcp006_odBoxOk 5
      ⟨14877, 15389, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_52 :
    pcp006_odBoxOk 5
      ⟨15389, 15901, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_53 :
    pcp006_odBoxOk 5
      ⟨15901, 16413, 1024, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_54 :
    pcp006_odBoxOk 5
      ⟨16413, 16925, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_55 :
    pcp006_odBoxOk 5
      ⟨16925, 17437, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_56 :
    pcp006_odBoxOk 5
      ⟨17437, 17949, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_57 :
    pcp006_odBoxOk 5
      ⟨17949, 18461, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_58 :
    pcp006_odBoxOk 5
      ⟨18461, 18973, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_59 :
    pcp006_odBoxOk 5
      ⟨18973, 19485, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_60 :
    pcp006_odBoxOk 5
      ⟨19485, 19997, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_61 :
    pcp006_odBoxOk 5
      ⟨19997, 20509, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_62 :
    pcp006_odBoxOk 5
      ⟨20509, 21533, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_63 :
    pcp006_odBoxOk 5
      ⟨21533, 22557, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_64 :
    pcp006_odBoxOk 5
      ⟨22557, 23581, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_65 :
    pcp006_odBoxOk 5
      ⟨23581, 24605, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_66 :
    pcp006_odBoxOk 5
      ⟨24605, 25629, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_67 :
    pcp006_odBoxOk 5
      ⟨25629, 26653, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_68 :
    pcp006_odBoxOk 5
      ⟨26653, 27677, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_69 :
    pcp006_odBoxOk 5
      ⟨27677, 28701, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_70 :
    pcp006_odBoxOk 5
      ⟨28701, 29725, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_71 :
    pcp006_odBoxOk 5
      ⟨29725, 30749, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_72 :
    pcp006_odBoxOk 5
      ⟨30749, 31773, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_73 :
    pcp006_odBoxOk 5
      ⟨31773, 32797, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_74 :
    pcp006_odBoxOk 5
      ⟨32797, 33821, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_75 :
    pcp006_odBoxOk 5
      ⟨33821, 34845, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_76 :
    pcp006_odBoxOk 5
      ⟨34845, 36893, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_77 :
    pcp006_odBoxOk 5
      ⟨36893, 38941, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_78 :
    pcp006_odBoxOk 5
      ⟨38941, 40989, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_79 :
    pcp006_odBoxOk 5
      ⟨40989, 43037, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_80 :
    pcp006_odBoxOk 5
      ⟨43037, 45085, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_81 :
    pcp006_odBoxOk 5
      ⟨90170, 94237, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od5_s2_82 :
    pcp006_odBoxOk 5
      ⟨94237, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7215, 7217, 1024, 47, 13, 1, false⟩, ⟨7217, 7221, 1024, 47, 13, 1, false⟩,
   ⟨7221, 7229, 1024, 41, 13, 1, false⟩, ⟨7229, 7245, 1024, 41, 15, 1, false⟩,
   ⟨7245, 7261, 1024, 41, 13, 1, false⟩, ⟨7261, 7277, 1024, 41, 12, 1, false⟩,
   ⟨7277, 7293, 1024, 41, 12, 1, false⟩, ⟨7293, 7309, 1024, 41, 12, 1, false⟩,
   ⟨7309, 7325, 1024, 41, 12, 1, false⟩, ⟨7325, 7357, 1024, 41, 14, 1, false⟩,
   ⟨7357, 7389, 1024, 41, 12, 1, false⟩, ⟨7389, 7421, 1024, 41, 11, 1, false⟩,
   ⟨7421, 7453, 1024, 41, 11, 1, false⟩, ⟨7453, 7485, 1024, 41, 10, 1, false⟩,
   ⟨7485, 7517, 1024, 41, 10, 1, false⟩, ⟨7517, 7549, 1024, 41, 10, 1, false⟩,
   ⟨7549, 7581, 1024, 41, 10, 1, false⟩, ⟨7581, 7645, 1024, 41, 12, 1, false⟩,
   ⟨7645, 7709, 1024, 41, 10, 1, false⟩, ⟨7709, 7773, 1024, 41, 10, 1, false⟩,
   ⟨7773, 7837, 1024, 41, 9, 1, false⟩, ⟨7837, 7901, 1024, 41, 9, 1, false⟩,
   ⟨7901, 7965, 1024, 41, 9, 1, false⟩, ⟨7965, 8029, 1024, 41, 8, 1, false⟩,
   ⟨8029, 8093, 1024, 41, 8, 1, false⟩, ⟨8093, 8221, 1024, 41, 10, 1, false⟩,
   ⟨8221, 8349, 1024, 40, 9, 1, false⟩, ⟨8349, 8477, 1024, 40, 8, 1, false⟩,
   ⟨8477, 8605, 1024, 40, 8, 1, false⟩, ⟨8605, 8733, 1024, 40, 7, 1, false⟩,
   ⟨8733, 8861, 1024, 40, 7, 1, false⟩, ⟨8861, 8989, 1024, 40, 7, 1, false⟩,
   ⟨8989, 9117, 1024, 40, 7, 1, false⟩, ⟨9117, 9245, 1024, 40, 7, 1, false⟩,
   ⟨9245, 9501, 1024, 39, 9, 1, false⟩, ⟨9501, 9757, 1024, 39, 8, 1, false⟩,
   ⟨9757, 10013, 1024, 39, 7, 1, false⟩, ⟨10013, 10269, 1024, 39, 7, 1, false⟩,
   ⟨10269, 10525, 1024, 38, 7, 1, false⟩, ⟨10525, 10781, 1024, 38, 6, 1, false⟩,
   ⟨10781, 11037, 1024, 38, 6, 1, false⟩, ⟨11037, 11293, 1024, 38, 6, 1, false⟩,
   ⟨11293, 11549, 1024, 37, 6, 1, false⟩, ⟨11549, 11805, 1024, 37, 5, 1, false⟩,
   ⟨11805, 12061, 1024, 37, 5, 1, false⟩, ⟨12061, 12317, 1024, 37, 5, 1, false⟩,
   ⟨12317, 12829, 1024, 36, 9, 1, false⟩, ⟨12829, 13341, 1024, 36, 7, 1, false⟩,
   ⟨13341, 13853, 1024, 35, 6, 1, false⟩, ⟨13853, 14365, 1024, 35, 6, 1, false⟩,
   ⟨14365, 14877, 1024, 34, 6, 1, false⟩, ⟨14877, 15389, 1024, 34, 6, 1, false⟩,
   ⟨15389, 15901, 1024, 33, 5, 1, false⟩, ⟨15901, 16413, 1024, 33, 8, 0, false⟩,
   ⟨16413, 16925, 1024, 32, 6, 0, false⟩, ⟨16925, 17437, 1024, 32, 6, 0, false⟩,
   ⟨17437, 17949, 1024, 31, 5, 0, false⟩, ⟨17949, 18461, 1024, 31, 5, 0, false⟩,
   ⟨18461, 18973, 1024, 30, 5, 0, false⟩, ⟨18973, 19485, 1024, 30, 5, 0, false⟩]
def pcp006_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨19485, 19997, 1024, 29, 5, 0, false⟩, ⟨19997, 20509, 1024, 29, 5, 0, false⟩,
   ⟨20509, 21533, 1024, 28, 8, 1, false⟩, ⟨21533, 22557, 1024, 27, 6, 1, false⟩,
   ⟨22557, 23581, 1024, 26, 6, 0, false⟩, ⟨23581, 24605, 1024, 25, 6, 0, false⟩,
   ⟨24605, 25629, 1024, 24, 6, 0, false⟩, ⟨25629, 26653, 1024, 23, 5, 0, false⟩,
   ⟨26653, 27677, 1024, 22, 5, 0, false⟩, ⟨27677, 28701, 1024, 21, 5, 0, false⟩,
   ⟨28701, 29725, 1024, 20, 5, 0, false⟩, ⟨29725, 30749, 1024, 19, 5, 0, false⟩,
   ⟨30749, 31773, 1024, 18, 5, 0, false⟩, ⟨31773, 32797, 1024, 17, 4, 0, false⟩,
   ⟨32797, 33821, 1024, 16, 4, 0, false⟩, ⟨33821, 34845, 1024, 15, 4, 0, false⟩,
   ⟨34845, 36893, 1024, 14, 7, 0, false⟩, ⟨36893, 38941, 1024, 12, 6, 0, false⟩,
   ⟨38941, 40989, 1024, 10, 6, 0, false⟩, ⟨40989, 43037, 1024, 8, 6, 0, false⟩,
   ⟨43037, 45085, 1024, 6, 5, 0, false⟩, ⟨90170, 94237, 2048, 4, 4, 0, false⟩,
   ⟨94237, 98304, 2048, 2, 2, 0, false⟩]
def pcp006_od5_s2_boxes : List OddFastBox :=
  pcp006_od5_s2_boxes_c0 ++ pcp006_od5_s2_boxes_c1
private theorem pcp006_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 98304 2048
      19485 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 98304 2048
      7215 1024 (pcp006_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_59 <|
  hr
private theorem pcp006_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 98304 2048
      19485 1024 pcp006_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od5_s2_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 5 48 1 98304 2048
      7215 1024 pcp006_od5_s2_boxes = true :=
  pcp006_od5_s2_ok_s0 <|
  pcp006_od5_s2_ok_last

theorem pcp006_od5_s2 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 5
        7215 1024 98304 2048) :=
  pcp006_oddSeg 5 7215 1024 (by decide) 98304 2048 (by decide)
    pcp006_od5_s2_boxes rfl pcp006_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
