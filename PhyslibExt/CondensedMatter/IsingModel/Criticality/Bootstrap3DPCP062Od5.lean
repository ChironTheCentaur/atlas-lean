/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od5_s0_0 :
    pcp062_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_1 :
    pcp062_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_2 :
    pcp062_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_3 :
    pcp062_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_4 :
    pcp062_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_5 :
    pcp062_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_6 :
    pcp062_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_7 :
    pcp062_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_8 :
    pcp062_odBoxOk 5
      ⟨203, 204, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_9 :
    pcp062_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_10 :
    pcp062_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_11 :
    pcp062_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_12 :
    pcp062_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_13 :
    pcp062_odBoxOk 5
      ⟨412, 413, 64, 42, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_14 :
    pcp062_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_15 :
    pcp062_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_16 :
    pcp062_odBoxOk 5
      ⟨1656, 1657, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_17 :
    pcp062_odBoxOk 5
      ⟨1657, 1658, 256, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_18 :
    pcp062_odBoxOk 5
      ⟨3316, 3317, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od5_s0_19 :
    pcp062_odBoxOk 5
      ⟨3317, 3318, 512, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp062_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 12, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 11, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨202, 203, 32, 42, 12, 1, true⟩, ⟨203, 204, 32, 42, 15, 1, true⟩,
   ⟨408, 409, 64, 42, 12, 1, true⟩, ⟨409, 410, 64, 42, 13, 1, true⟩,
   ⟨410, 411, 64, 42, 13, 1, true⟩, ⟨411, 412, 64, 42, 14, 1, true⟩,
   ⟨412, 413, 64, 42, 17, 5, true⟩, ⟨826, 827, 128, 42, 14, 1, true⟩,
   ⟨827, 828, 128, 42, 14, 4, true⟩, ⟨1656, 1657, 256, 48, 14, 4, true⟩,
   ⟨1657, 1658, 256, 48, 15, 4, true⟩, ⟨3316, 3317, 512, 48, 15, 4, true⟩,
   ⟨3317, 3318, 512, 48, 16, 4, true⟩]
theorem pcp062_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 3318 512 96 16 pcp062_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od5_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 5
        96 16 3318 512) :=
  pcp062_oddSeg 5 96 16 (by decide) 3318 512 (by decide)
    pcp062_od5_s0_boxes rfl pcp062_od5_s0_ok

theorem pcp062_od5_s1_0 :
    pcp062_odBoxOk 5
      ⟨1695, 1696, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_1 :
    pcp062_odBoxOk 5
      ⟨1696, 1697, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_2 :
    pcp062_odBoxOk 5
      ⟨1697, 1698, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_3 :
    pcp062_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_4 :
    pcp062_odBoxOk 5
      ⟨1699, 1701, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_5 :
    pcp062_odBoxOk 5
      ⟨1701, 1703, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_6 :
    pcp062_odBoxOk 5
      ⟨1703, 1705, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_7 :
    pcp062_odBoxOk 5
      ⟨1705, 1707, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_8 :
    pcp062_odBoxOk 5
      ⟨1707, 1709, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_9 :
    pcp062_odBoxOk 5
      ⟨1709, 1711, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_10 :
    pcp062_odBoxOk 5
      ⟨1711, 1713, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_11 :
    pcp062_odBoxOk 5
      ⟨1713, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_12 :
    pcp062_odBoxOk 5
      ⟨1715, 1717, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_13 :
    pcp062_odBoxOk 5
      ⟨1717, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_14 :
    pcp062_odBoxOk 5
      ⟨1719, 1721, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_15 :
    pcp062_odBoxOk 5
      ⟨1721, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_16 :
    pcp062_odBoxOk 5
      ⟨1723, 1725, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_17 :
    pcp062_odBoxOk 5
      ⟨1725, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_18 :
    pcp062_odBoxOk 5
      ⟨1727, 1729, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_19 :
    pcp062_odBoxOk 5
      ⟨1729, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_20 :
    pcp062_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_21 :
    pcp062_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_22 :
    pcp062_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_23 :
    pcp062_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_24 :
    pcp062_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_25 :
    pcp062_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_26 :
    pcp062_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_27 :
    pcp062_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_28 :
    pcp062_odBoxOk 5
      ⟨1747, 1749, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_29 :
    pcp062_odBoxOk 5
      ⟨1749, 1751, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_30 :
    pcp062_odBoxOk 5
      ⟨1751, 1752, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_31 :
    pcp062_odBoxOk 5
      ⟨1752, 1753, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_32 :
    pcp062_odBoxOk 5
      ⟨1753, 1754, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_33 :
    pcp062_odBoxOk 5
      ⟨1754, 1755, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_34 :
    pcp062_odBoxOk 5
      ⟨1755, 1756, 256, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s1_35 :
    pcp062_odBoxOk 5
      ⟨3512, 3513, 512, 48, 20, 1, false⟩ = true := by
  decide +kernel
def pcp062_od5_s1_boxes : List OddFastBox :=
  [⟨1695, 1696, 256, 48, 16, 1, false⟩, ⟨1696, 1697, 256, 48, 15, 1, false⟩,
   ⟨1697, 1698, 256, 48, 15, 1, false⟩, ⟨1698, 1699, 256, 48, 14, 1, false⟩,
   ⟨1699, 1701, 256, 42, 17, 1, false⟩, ⟨1701, 1703, 256, 42, 16, 1, false⟩,
   ⟨1703, 1705, 256, 42, 15, 1, false⟩, ⟨1705, 1707, 256, 42, 14, 1, false⟩,
   ⟨1707, 1709, 256, 42, 14, 1, false⟩, ⟨1709, 1711, 256, 42, 14, 1, false⟩,
   ⟨1711, 1713, 256, 42, 14, 1, false⟩, ⟨1713, 1715, 256, 42, 14, 1, false⟩,
   ⟨1715, 1717, 256, 42, 14, 1, false⟩, ⟨1717, 1719, 256, 42, 14, 1, false⟩,
   ⟨1719, 1721, 256, 42, 14, 1, false⟩, ⟨1721, 1723, 256, 42, 14, 1, false⟩,
   ⟨1723, 1725, 256, 42, 14, 1, false⟩, ⟨1725, 1727, 256, 42, 14, 1, false⟩,
   ⟨1727, 1729, 256, 42, 14, 1, false⟩, ⟨1729, 1731, 256, 42, 14, 1, false⟩,
   ⟨1731, 1733, 256, 42, 14, 1, false⟩, ⟨1733, 1735, 256, 42, 14, 1, false⟩,
   ⟨1735, 1737, 256, 42, 14, 1, false⟩, ⟨1737, 1739, 256, 42, 14, 1, false⟩,
   ⟨1739, 1741, 256, 42, 14, 1, false⟩, ⟨1741, 1743, 256, 42, 14, 1, false⟩,
   ⟨1743, 1745, 256, 42, 14, 1, false⟩, ⟨1745, 1747, 256, 42, 14, 1, false⟩,
   ⟨1747, 1749, 256, 42, 15, 1, false⟩, ⟨1749, 1751, 256, 42, 16, 1, false⟩,
   ⟨1751, 1752, 256, 48, 14, 1, false⟩, ⟨1752, 1753, 256, 48, 15, 1, false⟩,
   ⟨1753, 1754, 256, 48, 15, 1, false⟩, ⟨1754, 1755, 256, 48, 16, 1, false⟩,
   ⟨1755, 1756, 256, 48, 18, 2, false⟩, ⟨3512, 3513, 512, 48, 20, 1, false⟩]
theorem pcp062_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 3513 512 1695 256 pcp062_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s1_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od5_s1 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 5
        1695 256 3513 512) :=
  pcp062_oddSeg 5 1695 256 (by decide) 3513 512 (by decide)
    pcp062_od5_s1_boxes rfl pcp062_od5_s1_ok

theorem pcp062_od5_s2_0 :
    pcp062_odBoxOk 5
      ⟨3593, 3595, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_1 :
    pcp062_odBoxOk 5
      ⟨3595, 3599, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_2 :
    pcp062_odBoxOk 5
      ⟨3599, 3603, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_3 :
    pcp062_odBoxOk 5
      ⟨3603, 3607, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_4 :
    pcp062_odBoxOk 5
      ⟨3607, 3611, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_5 :
    pcp062_odBoxOk 5
      ⟨3611, 3615, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_6 :
    pcp062_odBoxOk 5
      ⟨3615, 3623, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_7 :
    pcp062_odBoxOk 5
      ⟨3623, 3631, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_8 :
    pcp062_odBoxOk 5
      ⟨3631, 3639, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_9 :
    pcp062_odBoxOk 5
      ⟨3639, 3647, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_10 :
    pcp062_odBoxOk 5
      ⟨3647, 3655, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_11 :
    pcp062_odBoxOk 5
      ⟨3655, 3663, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_12 :
    pcp062_odBoxOk 5
      ⟨3663, 3671, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_13 :
    pcp062_odBoxOk 5
      ⟨3671, 3679, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_14 :
    pcp062_odBoxOk 5
      ⟨3679, 3695, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_15 :
    pcp062_odBoxOk 5
      ⟨3695, 3711, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_16 :
    pcp062_odBoxOk 5
      ⟨3711, 3727, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_17 :
    pcp062_odBoxOk 5
      ⟨3727, 3743, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_18 :
    pcp062_odBoxOk 5
      ⟨3743, 3759, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_19 :
    pcp062_odBoxOk 5
      ⟨3759, 3775, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_20 :
    pcp062_odBoxOk 5
      ⟨3775, 3791, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_21 :
    pcp062_odBoxOk 5
      ⟨3791, 3807, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_22 :
    pcp062_odBoxOk 5
      ⟨3807, 3839, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_23 :
    pcp062_odBoxOk 5
      ⟨3839, 3871, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_24 :
    pcp062_odBoxOk 5
      ⟨3871, 3903, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_25 :
    pcp062_odBoxOk 5
      ⟨3903, 3935, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_26 :
    pcp062_odBoxOk 5
      ⟨3935, 3967, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_27 :
    pcp062_odBoxOk 5
      ⟨3967, 3999, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_28 :
    pcp062_odBoxOk 5
      ⟨3999, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_29 :
    pcp062_odBoxOk 5
      ⟨4031, 4063, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_30 :
    pcp062_odBoxOk 5
      ⟨4063, 4095, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_31 :
    pcp062_odBoxOk 5
      ⟨4095, 4159, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_32 :
    pcp062_odBoxOk 5
      ⟨4159, 4223, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_33 :
    pcp062_odBoxOk 5
      ⟨4223, 4287, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_34 :
    pcp062_odBoxOk 5
      ⟨4287, 4351, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_35 :
    pcp062_odBoxOk 5
      ⟨4351, 4415, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_36 :
    pcp062_odBoxOk 5
      ⟨4415, 4479, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_37 :
    pcp062_odBoxOk 5
      ⟨4479, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_38 :
    pcp062_odBoxOk 5
      ⟨4543, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_39 :
    pcp062_odBoxOk 5
      ⟨4607, 4671, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_40 :
    pcp062_odBoxOk 5
      ⟨4671, 4735, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_41 :
    pcp062_odBoxOk 5
      ⟨4735, 4863, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_42 :
    pcp062_odBoxOk 5
      ⟨4863, 4991, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_43 :
    pcp062_odBoxOk 5
      ⟨4991, 5119, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_44 :
    pcp062_odBoxOk 5
      ⟨5119, 5247, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_45 :
    pcp062_odBoxOk 5
      ⟨5247, 5375, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_46 :
    pcp062_odBoxOk 5
      ⟨5375, 5503, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_47 :
    pcp062_odBoxOk 5
      ⟨5503, 5631, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_48 :
    pcp062_odBoxOk 5
      ⟨5631, 5759, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_49 :
    pcp062_odBoxOk 5
      ⟨5759, 5887, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_50 :
    pcp062_odBoxOk 5
      ⟨5887, 6015, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_51 :
    pcp062_odBoxOk 5
      ⟨6015, 6143, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_52 :
    pcp062_odBoxOk 5
      ⟨6143, 6271, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_53 :
    pcp062_odBoxOk 5
      ⟨6271, 6399, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_54 :
    pcp062_odBoxOk 5
      ⟨6399, 6527, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_55 :
    pcp062_odBoxOk 5
      ⟨6527, 6783, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_56 :
    pcp062_odBoxOk 5
      ⟨6783, 7039, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_57 :
    pcp062_odBoxOk 5
      ⟨7039, 7295, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_58 :
    pcp062_odBoxOk 5
      ⟨7295, 7551, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_59 :
    pcp062_odBoxOk 5
      ⟨7551, 7807, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_60 :
    pcp062_odBoxOk 5
      ⟨7807, 8063, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_61 :
    pcp062_odBoxOk 5
      ⟨8063, 8319, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_62 :
    pcp062_odBoxOk 5
      ⟨8319, 8575, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_63 :
    pcp062_odBoxOk 5
      ⟨8575, 8831, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_64 :
    pcp062_odBoxOk 5
      ⟨8831, 9087, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_65 :
    pcp062_odBoxOk 5
      ⟨9087, 9343, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_66 :
    pcp062_odBoxOk 5
      ⟨9343, 9599, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_67 :
    pcp062_odBoxOk 5
      ⟨9599, 9855, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_68 :
    pcp062_odBoxOk 5
      ⟨9855, 10111, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_69 :
    pcp062_odBoxOk 5
      ⟨10111, 10367, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_70 :
    pcp062_odBoxOk 5
      ⟨10367, 10879, 512, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_71 :
    pcp062_odBoxOk 5
      ⟨10879, 11391, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_72 :
    pcp062_odBoxOk 5
      ⟨11391, 11903, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_73 :
    pcp062_odBoxOk 5
      ⟨11903, 12415, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_74 :
    pcp062_odBoxOk 5
      ⟨12415, 12927, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_75 :
    pcp062_odBoxOk 5
      ⟨12927, 13439, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_76 :
    pcp062_odBoxOk 5
      ⟨13439, 13951, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_77 :
    pcp062_odBoxOk 5
      ⟨13951, 14463, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_78 :
    pcp062_odBoxOk 5
      ⟨14463, 14975, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_79 :
    pcp062_odBoxOk 5
      ⟨14975, 15487, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_80 :
    pcp062_odBoxOk 5
      ⟨15487, 15999, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_81 :
    pcp062_odBoxOk 5
      ⟨15999, 16511, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_82 :
    pcp062_odBoxOk 5
      ⟨16511, 17023, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_83 :
    pcp062_odBoxOk 5
      ⟨17023, 18047, 512, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_84 :
    pcp062_odBoxOk 5
      ⟨18047, 19071, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_85 :
    pcp062_odBoxOk 5
      ⟨19071, 20095, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_86 :
    pcp062_odBoxOk 5
      ⟨20095, 21119, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_87 :
    pcp062_odBoxOk 5
      ⟨21119, 22143, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_88 :
    pcp062_odBoxOk 5
      ⟨22143, 23167, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od5_s2_89 :
    pcp062_odBoxOk 5
      ⟨23167, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp062_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨3593, 3595, 512, 47, 14, 1, false⟩, ⟨3595, 3599, 512, 41, 15, 1, false⟩,
   ⟨3599, 3603, 512, 41, 14, 1, false⟩, ⟨3603, 3607, 512, 41, 14, 1, false⟩,
   ⟨3607, 3611, 512, 41, 13, 1, false⟩, ⟨3611, 3615, 512, 41, 13, 1, false⟩,
   ⟨3615, 3623, 512, 41, 14, 1, false⟩, ⟨3623, 3631, 512, 41, 13, 1, false⟩,
   ⟨3631, 3639, 512, 41, 12, 1, false⟩, ⟨3639, 3647, 512, 41, 12, 1, false⟩,
   ⟨3647, 3655, 512, 41, 12, 1, false⟩, ⟨3655, 3663, 512, 41, 12, 1, false⟩,
   ⟨3663, 3671, 512, 41, 12, 1, false⟩, ⟨3671, 3679, 512, 41, 11, 1, false⟩,
   ⟨3679, 3695, 512, 41, 13, 1, false⟩, ⟨3695, 3711, 512, 41, 12, 1, false⟩,
   ⟨3711, 3727, 512, 41, 11, 1, false⟩, ⟨3727, 3743, 512, 41, 11, 1, false⟩,
   ⟨3743, 3759, 512, 41, 10, 1, false⟩, ⟨3759, 3775, 512, 41, 10, 1, false⟩,
   ⟨3775, 3791, 512, 41, 10, 1, false⟩, ⟨3791, 3807, 512, 41, 10, 1, false⟩,
   ⟨3807, 3839, 512, 41, 13, 1, false⟩, ⟨3839, 3871, 512, 41, 11, 1, false⟩,
   ⟨3871, 3903, 512, 41, 10, 1, false⟩, ⟨3903, 3935, 512, 41, 10, 1, false⟩,
   ⟨3935, 3967, 512, 41, 9, 1, false⟩, ⟨3967, 3999, 512, 41, 9, 1, false⟩,
   ⟨3999, 4031, 512, 41, 8, 1, false⟩, ⟨4031, 4063, 512, 41, 8, 1, false⟩,
   ⟨4063, 4095, 512, 41, 8, 1, false⟩, ⟨4095, 4159, 512, 41, 11, 1, false⟩,
   ⟨4159, 4223, 512, 40, 9, 1, false⟩, ⟨4223, 4287, 512, 40, 8, 1, false⟩,
   ⟨4287, 4351, 512, 40, 8, 1, false⟩, ⟨4351, 4415, 512, 40, 8, 1, false⟩,
   ⟨4415, 4479, 512, 40, 7, 1, false⟩, ⟨4479, 4543, 512, 40, 7, 1, false⟩,
   ⟨4543, 4607, 512, 40, 7, 1, false⟩, ⟨4607, 4671, 512, 40, 7, 1, false⟩,
   ⟨4671, 4735, 512, 39, 7, 1, false⟩, ⟨4735, 4863, 512, 39, 10, 1, false⟩,
   ⟨4863, 4991, 512, 39, 8, 1, false⟩, ⟨4991, 5119, 512, 39, 7, 1, false⟩,
   ⟨5119, 5247, 512, 39, 7, 1, false⟩, ⟨5247, 5375, 512, 38, 7, 1, false⟩,
   ⟨5375, 5503, 512, 38, 6, 1, false⟩, ⟨5503, 5631, 512, 38, 6, 1, false⟩,
   ⟨5631, 5759, 512, 38, 6, 1, false⟩, ⟨5759, 5887, 512, 37, 6, 1, false⟩,
   ⟨5887, 6015, 512, 37, 5, 1, false⟩, ⟨6015, 6143, 512, 37, 5, 1, false⟩,
   ⟨6143, 6271, 512, 37, 5, 1, false⟩, ⟨6271, 6399, 512, 36, 5, 1, false⟩,
   ⟨6399, 6527, 512, 36, 5, 1, false⟩, ⟨6527, 6783, 512, 36, 8, 1, false⟩,
   ⟨6783, 7039, 512, 35, 7, 1, false⟩, ⟨7039, 7295, 512, 35, 6, 1, false⟩,
   ⟨7295, 7551, 512, 34, 6, 1, false⟩, ⟨7551, 7807, 512, 34, 6, 1, false⟩]
def pcp062_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨7807, 8063, 512, 33, 5, 1, false⟩, ⟨8063, 8319, 512, 33, 6, 0, false⟩,
   ⟨8319, 8575, 512, 32, 6, 0, false⟩, ⟨8575, 8831, 512, 32, 5, 0, false⟩,
   ⟨8831, 9087, 512, 31, 5, 0, false⟩, ⟨9087, 9343, 512, 31, 5, 0, false⟩,
   ⟨9343, 9599, 512, 30, 5, 0, false⟩, ⟨9599, 9855, 512, 30, 5, 0, false⟩,
   ⟨9855, 10111, 512, 29, 4, 0, false⟩, ⟨10111, 10367, 512, 29, 4, 0, false⟩,
   ⟨10367, 10879, 512, 28, 8, 1, false⟩, ⟨10879, 11391, 512, 27, 7, 0, false⟩,
   ⟨11391, 11903, 512, 26, 6, 0, false⟩, ⟨11903, 12415, 512, 25, 6, 0, false⟩,
   ⟨12415, 12927, 512, 24, 5, 0, false⟩, ⟨12927, 13439, 512, 23, 5, 0, false⟩,
   ⟨13439, 13951, 512, 22, 5, 0, false⟩, ⟨13951, 14463, 512, 21, 5, 0, false⟩,
   ⟨14463, 14975, 512, 20, 5, 0, false⟩, ⟨14975, 15487, 512, 19, 4, 0, false⟩,
   ⟨15487, 15999, 512, 18, 4, 0, false⟩, ⟨15999, 16511, 512, 17, 4, 0, false⟩,
   ⟨16511, 17023, 512, 16, 4, 0, false⟩, ⟨17023, 18047, 512, 15, 8, 1, false⟩,
   ⟨18047, 19071, 512, 13, 6, 0, false⟩, ⟨19071, 20095, 512, 11, 6, 0, false⟩,
   ⟨20095, 21119, 512, 9, 5, 0, false⟩, ⟨21119, 22143, 512, 7, 5, 0, false⟩,
   ⟨22143, 23167, 512, 5, 4, 0, false⟩, ⟨23167, 24576, 512, 3, 3, 0, false⟩]
def pcp062_od5_s2_boxes : List OddFastBox :=
  pcp062_od5_s2_boxes_c0 ++ pcp062_od5_s2_boxes_c1
private theorem pcp062_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 24576 512
      7807 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 24576 512
      3593 512 (pcp062_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_59 <|
  hr
private theorem pcp062_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 24576 512
      7807 512 pcp062_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od5_s2_89 <|
  checkOddSegFast_nil (by decide)
theorem pcp062_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 5 48 1 24576 512
      3593 512 pcp062_od5_s2_boxes = true :=
  pcp062_od5_s2_ok_s0 <|
  pcp062_od5_s2_ok_last

theorem pcp062_od5_s2 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 5
        3593 512 24576 512) :=
  pcp062_oddSeg 5 3593 512 (by decide) 24576 512 (by decide)
    pcp062_od5_s2_boxes rfl pcp062_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
