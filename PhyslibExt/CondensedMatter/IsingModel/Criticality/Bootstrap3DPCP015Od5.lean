/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od5_s0_0 :
    pcp015_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_1 :
    pcp015_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_2 :
    pcp015_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_3 :
    pcp015_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_4 :
    pcp015_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_5 :
    pcp015_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_6 :
    pcp015_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_7 :
    pcp015_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_8 :
    pcp015_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_9 :
    pcp015_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_10 :
    pcp015_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_11 :
    pcp015_odBoxOk 5
      ⟨816, 817, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_12 :
    pcp015_odBoxOk 5
      ⟨817, 818, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_13 :
    pcp015_odBoxOk 5
      ⟨818, 819, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_14 :
    pcp015_odBoxOk 5
      ⟨1638, 1639, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_15 :
    pcp015_odBoxOk 5
      ⟨3278, 3279, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od5_s0_16 :
    pcp015_odBoxOk 5
      ⟨3279, 3280, 512, 48, 17, 5, true⟩ = true := by
  decide +kernel
def pcp015_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨98, 99, 16, 42, 12, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨201, 202, 32, 42, 13, 1, true⟩,
   ⟨404, 405, 64, 42, 12, 1, true⟩, ⟨405, 406, 64, 42, 13, 1, true⟩,
   ⟨406, 407, 64, 42, 13, 1, true⟩, ⟨407, 408, 64, 42, 14, 1, true⟩,
   ⟨816, 817, 128, 42, 14, 1, true⟩, ⟨817, 818, 128, 42, 15, 1, true⟩,
   ⟨818, 819, 128, 42, 14, 4, true⟩, ⟨1638, 1639, 256, 48, 14, 4, true⟩,
   ⟨3278, 3279, 512, 48, 15, 4, true⟩, ⟨3279, 3280, 512, 48, 17, 5, true⟩]
theorem pcp015_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 3280 512 96 16 pcp015_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od5_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 5
        96 16 3280 512) :=
  pcp015_oddSeg 5 96 16 (by decide) 3280 512 (by decide)
    pcp015_od5_s0_boxes rfl pcp015_od5_s0_ok

theorem pcp015_od5_s1_0 :
    pcp015_odBoxOk 5
      ⟨1668, 1669, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_1 :
    pcp015_odBoxOk 5
      ⟨1669, 1670, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_2 :
    pcp015_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_3 :
    pcp015_odBoxOk 5
      ⟨1671, 1673, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_4 :
    pcp015_odBoxOk 5
      ⟨1673, 1675, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_5 :
    pcp015_odBoxOk 5
      ⟨1675, 1677, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_6 :
    pcp015_odBoxOk 5
      ⟨1677, 1679, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_7 :
    pcp015_odBoxOk 5
      ⟨1679, 1681, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_8 :
    pcp015_odBoxOk 5
      ⟨1681, 1683, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_9 :
    pcp015_odBoxOk 5
      ⟨1683, 1685, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_10 :
    pcp015_odBoxOk 5
      ⟨1685, 1687, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_11 :
    pcp015_odBoxOk 5
      ⟨1687, 1689, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_12 :
    pcp015_odBoxOk 5
      ⟨1689, 1691, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_13 :
    pcp015_odBoxOk 5
      ⟨1691, 1695, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_14 :
    pcp015_odBoxOk 5
      ⟨1695, 1699, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_15 :
    pcp015_odBoxOk 5
      ⟨1699, 1703, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_16 :
    pcp015_odBoxOk 5
      ⟨1703, 1707, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_17 :
    pcp015_odBoxOk 5
      ⟨1707, 1711, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_18 :
    pcp015_odBoxOk 5
      ⟨1711, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_19 :
    pcp015_odBoxOk 5
      ⟨1715, 1719, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_20 :
    pcp015_odBoxOk 5
      ⟨1719, 1723, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_21 :
    pcp015_odBoxOk 5
      ⟨1723, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_22 :
    pcp015_odBoxOk 5
      ⟨1727, 1731, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_23 :
    pcp015_odBoxOk 5
      ⟨1731, 1735, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_24 :
    pcp015_odBoxOk 5
      ⟨1735, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_25 :
    pcp015_odBoxOk 5
      ⟨1737, 1739, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_26 :
    pcp015_odBoxOk 5
      ⟨1739, 1741, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_27 :
    pcp015_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_28 :
    pcp015_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_29 :
    pcp015_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_30 :
    pcp015_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_31 :
    pcp015_odBoxOk 5
      ⟨1749, 1751, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_32 :
    pcp015_odBoxOk 5
      ⟨1751, 1752, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_33 :
    pcp015_odBoxOk 5
      ⟨1752, 1753, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_34 :
    pcp015_odBoxOk 5
      ⟨1753, 1754, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s1_35 :
    pcp015_odBoxOk 5
      ⟨3508, 3509, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
def pcp015_od5_s1_boxes : List OddFastBox :=
  [⟨1668, 1669, 256, 48, 16, 1, false⟩, ⟨1669, 1670, 256, 48, 15, 1, false⟩,
   ⟨1670, 1671, 256, 48, 14, 1, false⟩, ⟨1671, 1673, 256, 42, 16, 1, false⟩,
   ⟨1673, 1675, 256, 42, 15, 1, false⟩, ⟨1675, 1677, 256, 42, 14, 1, false⟩,
   ⟨1677, 1679, 256, 42, 14, 1, false⟩, ⟨1679, 1681, 256, 42, 14, 1, false⟩,
   ⟨1681, 1683, 256, 42, 14, 1, false⟩, ⟨1683, 1685, 256, 42, 13, 1, false⟩,
   ⟨1685, 1687, 256, 42, 13, 1, false⟩, ⟨1687, 1689, 256, 42, 13, 1, false⟩,
   ⟨1689, 1691, 256, 42, 13, 1, false⟩, ⟨1691, 1695, 256, 42, 16, 1, false⟩,
   ⟨1695, 1699, 256, 42, 14, 1, false⟩, ⟨1699, 1703, 256, 42, 14, 1, false⟩,
   ⟨1703, 1707, 256, 42, 14, 1, false⟩, ⟨1707, 1711, 256, 42, 14, 1, false⟩,
   ⟨1711, 1715, 256, 42, 14, 1, false⟩, ⟨1715, 1719, 256, 42, 14, 1, false⟩,
   ⟨1719, 1723, 256, 42, 14, 1, false⟩, ⟨1723, 1727, 256, 42, 14, 1, false⟩,
   ⟨1727, 1731, 256, 42, 14, 1, false⟩, ⟨1731, 1735, 256, 42, 16, 1, false⟩,
   ⟨1735, 1737, 256, 42, 13, 1, false⟩, ⟨1737, 1739, 256, 42, 13, 1, false⟩,
   ⟨1739, 1741, 256, 42, 13, 1, false⟩, ⟨1741, 1743, 256, 42, 14, 1, false⟩,
   ⟨1743, 1745, 256, 42, 14, 1, false⟩, ⟨1745, 1747, 256, 42, 14, 1, false⟩,
   ⟨1747, 1749, 256, 42, 14, 1, false⟩, ⟨1749, 1751, 256, 42, 15, 1, false⟩,
   ⟨1751, 1752, 256, 48, 14, 1, false⟩, ⟨1752, 1753, 256, 48, 15, 1, false⟩,
   ⟨1753, 1754, 256, 48, 16, 1, false⟩, ⟨3508, 3509, 512, 48, 18, 1, false⟩]
theorem pcp015_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 3509 512 1668 256 pcp015_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s1_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od5_s1 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 5
        1668 256 3509 512) :=
  pcp015_oddSeg 5 1668 256 (by decide) 3509 512 (by decide)
    pcp015_od5_s1_boxes rfl pcp015_od5_s1_ok

theorem pcp015_od5_s2_0 :
    pcp015_odBoxOk 5
      ⟨3581, 3583, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_1 :
    pcp015_odBoxOk 5
      ⟨3583, 3587, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_2 :
    pcp015_odBoxOk 5
      ⟨3587, 3591, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_3 :
    pcp015_odBoxOk 5
      ⟨3591, 3595, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_4 :
    pcp015_odBoxOk 5
      ⟨3595, 3599, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_5 :
    pcp015_odBoxOk 5
      ⟨3599, 3607, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_6 :
    pcp015_odBoxOk 5
      ⟨3607, 3615, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_7 :
    pcp015_odBoxOk 5
      ⟨3615, 3623, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_8 :
    pcp015_odBoxOk 5
      ⟨3623, 3631, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_9 :
    pcp015_odBoxOk 5
      ⟨3631, 3639, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_10 :
    pcp015_odBoxOk 5
      ⟨3639, 3647, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_11 :
    pcp015_odBoxOk 5
      ⟨3647, 3663, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_12 :
    pcp015_odBoxOk 5
      ⟨3663, 3679, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_13 :
    pcp015_odBoxOk 5
      ⟨3679, 3695, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_14 :
    pcp015_odBoxOk 5
      ⟨3695, 3711, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_15 :
    pcp015_odBoxOk 5
      ⟨3711, 3727, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_16 :
    pcp015_odBoxOk 5
      ⟨3727, 3743, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_17 :
    pcp015_odBoxOk 5
      ⟨3743, 3759, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_18 :
    pcp015_odBoxOk 5
      ⟨3759, 3775, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_19 :
    pcp015_odBoxOk 5
      ⟨3775, 3807, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_20 :
    pcp015_odBoxOk 5
      ⟨3807, 3839, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_21 :
    pcp015_odBoxOk 5
      ⟨3839, 3871, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_22 :
    pcp015_odBoxOk 5
      ⟨3871, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_23 :
    pcp015_odBoxOk 5
      ⟨3903, 3935, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_24 :
    pcp015_odBoxOk 5
      ⟨3935, 3967, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_25 :
    pcp015_odBoxOk 5
      ⟨3967, 3999, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_26 :
    pcp015_odBoxOk 5
      ⟨3999, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_27 :
    pcp015_odBoxOk 5
      ⟨4031, 4095, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_28 :
    pcp015_odBoxOk 5
      ⟨4095, 4159, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_29 :
    pcp015_odBoxOk 5
      ⟨4159, 4223, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_30 :
    pcp015_odBoxOk 5
      ⟨4223, 4287, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_31 :
    pcp015_odBoxOk 5
      ⟨4287, 4351, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_32 :
    pcp015_odBoxOk 5
      ⟨4351, 4415, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_33 :
    pcp015_odBoxOk 5
      ⟨4415, 4479, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_34 :
    pcp015_odBoxOk 5
      ⟨4479, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_35 :
    pcp015_odBoxOk 5
      ⟨4543, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_36 :
    pcp015_odBoxOk 5
      ⟨4607, 4671, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_37 :
    pcp015_odBoxOk 5
      ⟨4671, 4799, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_38 :
    pcp015_odBoxOk 5
      ⟨4799, 4927, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_39 :
    pcp015_odBoxOk 5
      ⟨4927, 5055, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_40 :
    pcp015_odBoxOk 5
      ⟨5055, 5183, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_41 :
    pcp015_odBoxOk 5
      ⟨5183, 5311, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_42 :
    pcp015_odBoxOk 5
      ⟨5311, 5439, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_43 :
    pcp015_odBoxOk 5
      ⟨5439, 5567, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_44 :
    pcp015_odBoxOk 5
      ⟨5567, 5695, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_45 :
    pcp015_odBoxOk 5
      ⟨5695, 5823, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_46 :
    pcp015_odBoxOk 5
      ⟨5823, 5951, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_47 :
    pcp015_odBoxOk 5
      ⟨5951, 6079, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_48 :
    pcp015_odBoxOk 5
      ⟨6079, 6207, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_49 :
    pcp015_odBoxOk 5
      ⟨6207, 6335, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_50 :
    pcp015_odBoxOk 5
      ⟨6335, 6463, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_51 :
    pcp015_odBoxOk 5
      ⟨6463, 6591, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_52 :
    pcp015_odBoxOk 5
      ⟨6591, 6847, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_53 :
    pcp015_odBoxOk 5
      ⟨6847, 7103, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_54 :
    pcp015_odBoxOk 5
      ⟨7103, 7359, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_55 :
    pcp015_odBoxOk 5
      ⟨7359, 7615, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_56 :
    pcp015_odBoxOk 5
      ⟨7615, 7871, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_57 :
    pcp015_odBoxOk 5
      ⟨7871, 8127, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_58 :
    pcp015_odBoxOk 5
      ⟨8127, 8383, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_59 :
    pcp015_odBoxOk 5
      ⟨8383, 8639, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_60 :
    pcp015_odBoxOk 5
      ⟨8639, 8895, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_61 :
    pcp015_odBoxOk 5
      ⟨8895, 9151, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_62 :
    pcp015_odBoxOk 5
      ⟨9151, 9407, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_63 :
    pcp015_odBoxOk 5
      ⟨9407, 9663, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_64 :
    pcp015_odBoxOk 5
      ⟨9663, 9919, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_65 :
    pcp015_odBoxOk 5
      ⟨9919, 10175, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_66 :
    pcp015_odBoxOk 5
      ⟨10175, 10431, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_67 :
    pcp015_odBoxOk 5
      ⟨10431, 10687, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_68 :
    pcp015_odBoxOk 5
      ⟨10687, 11199, 512, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_69 :
    pcp015_odBoxOk 5
      ⟨11199, 11711, 512, 27, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_70 :
    pcp015_odBoxOk 5
      ⟨11711, 12223, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_71 :
    pcp015_odBoxOk 5
      ⟨12223, 12735, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_72 :
    pcp015_odBoxOk 5
      ⟨12735, 13247, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_73 :
    pcp015_odBoxOk 5
      ⟨13247, 13759, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_74 :
    pcp015_odBoxOk 5
      ⟨13759, 14271, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_75 :
    pcp015_odBoxOk 5
      ⟨14271, 14783, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_76 :
    pcp015_odBoxOk 5
      ⟨14783, 15295, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_77 :
    pcp015_odBoxOk 5
      ⟨15295, 15807, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_78 :
    pcp015_odBoxOk 5
      ⟨15807, 16319, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_79 :
    pcp015_odBoxOk 5
      ⟨16319, 16831, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_80 :
    pcp015_odBoxOk 5
      ⟨16831, 17343, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_81 :
    pcp015_odBoxOk 5
      ⟨17343, 18367, 512, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_82 :
    pcp015_odBoxOk 5
      ⟨18367, 19391, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_83 :
    pcp015_odBoxOk 5
      ⟨19391, 20415, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_84 :
    pcp015_odBoxOk 5
      ⟨20415, 21439, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_85 :
    pcp015_odBoxOk 5
      ⟨21439, 22463, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_86 :
    pcp015_odBoxOk 5
      ⟨22463, 23487, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od5_s2_87 :
    pcp015_odBoxOk 5
      ⟨23487, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨3581, 3583, 512, 48, 15, 1, false⟩, ⟨3583, 3587, 512, 42, 16, 1, false⟩,
   ⟨3587, 3591, 512, 41, 14, 1, false⟩, ⟨3591, 3595, 512, 41, 14, 1, false⟩,
   ⟨3595, 3599, 512, 41, 13, 1, false⟩, ⟨3599, 3607, 512, 41, 14, 1, false⟩,
   ⟨3607, 3615, 512, 41, 13, 1, false⟩, ⟨3615, 3623, 512, 41, 12, 1, false⟩,
   ⟨3623, 3631, 512, 41, 12, 1, false⟩, ⟨3631, 3639, 512, 41, 12, 1, false⟩,
   ⟨3639, 3647, 512, 41, 12, 1, false⟩, ⟨3647, 3663, 512, 41, 14, 1, false⟩,
   ⟨3663, 3679, 512, 41, 12, 1, false⟩, ⟨3679, 3695, 512, 41, 11, 1, false⟩,
   ⟨3695, 3711, 512, 41, 11, 1, false⟩, ⟨3711, 3727, 512, 41, 10, 1, false⟩,
   ⟨3727, 3743, 512, 41, 10, 1, false⟩, ⟨3743, 3759, 512, 41, 10, 1, false⟩,
   ⟨3759, 3775, 512, 41, 10, 1, false⟩, ⟨3775, 3807, 512, 41, 12, 1, false⟩,
   ⟨3807, 3839, 512, 41, 10, 1, false⟩, ⟨3839, 3871, 512, 41, 10, 1, false⟩,
   ⟨3871, 3903, 512, 41, 9, 1, false⟩, ⟨3903, 3935, 512, 41, 9, 1, false⟩,
   ⟨3935, 3967, 512, 41, 9, 1, false⟩, ⟨3967, 3999, 512, 41, 8, 1, false⟩,
   ⟨3999, 4031, 512, 41, 8, 1, false⟩, ⟨4031, 4095, 512, 41, 11, 1, false⟩,
   ⟨4095, 4159, 512, 41, 9, 1, false⟩, ⟨4159, 4223, 512, 40, 8, 1, false⟩,
   ⟨4223, 4287, 512, 40, 8, 1, false⟩, ⟨4287, 4351, 512, 40, 7, 1, false⟩,
   ⟨4351, 4415, 512, 40, 7, 1, false⟩, ⟨4415, 4479, 512, 40, 7, 1, false⟩,
   ⟨4479, 4543, 512, 40, 7, 1, false⟩, ⟨4543, 4607, 512, 40, 7, 1, false⟩,
   ⟨4607, 4671, 512, 40, 6, 1, false⟩, ⟨4671, 4799, 512, 39, 9, 1, false⟩,
   ⟨4799, 4927, 512, 39, 7, 1, false⟩, ⟨4927, 5055, 512, 39, 7, 1, false⟩,
   ⟨5055, 5183, 512, 39, 7, 1, false⟩, ⟨5183, 5311, 512, 38, 7, 1, false⟩,
   ⟨5311, 5439, 512, 38, 6, 1, false⟩, ⟨5439, 5567, 512, 38, 6, 1, false⟩,
   ⟨5567, 5695, 512, 38, 6, 1, false⟩, ⟨5695, 5823, 512, 37, 6, 1, false⟩,
   ⟨5823, 5951, 512, 37, 5, 1, false⟩, ⟨5951, 6079, 512, 37, 5, 1, false⟩,
   ⟨6079, 6207, 512, 37, 5, 1, false⟩, ⟨6207, 6335, 512, 36, 5, 1, false⟩,
   ⟨6335, 6463, 512, 36, 5, 1, false⟩, ⟨6463, 6591, 512, 36, 5, 1, false⟩,
   ⟨6591, 6847, 512, 36, 7, 1, false⟩, ⟨6847, 7103, 512, 35, 7, 1, false⟩,
   ⟨7103, 7359, 512, 35, 6, 1, false⟩, ⟨7359, 7615, 512, 34, 6, 1, false⟩,
   ⟨7615, 7871, 512, 34, 6, 1, false⟩, ⟨7871, 8127, 512, 33, 5, 1, false⟩,
   ⟨8127, 8383, 512, 33, 5, 1, false⟩, ⟨8383, 8639, 512, 32, 6, 0, false⟩]
def pcp015_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨8639, 8895, 512, 32, 6, 0, false⟩, ⟨8895, 9151, 512, 31, 5, 0, false⟩,
   ⟨9151, 9407, 512, 31, 5, 0, false⟩, ⟨9407, 9663, 512, 30, 5, 0, false⟩,
   ⟨9663, 9919, 512, 30, 5, 0, false⟩, ⟨9919, 10175, 512, 29, 5, 0, false⟩,
   ⟨10175, 10431, 512, 29, 4, 0, false⟩, ⟨10431, 10687, 512, 28, 4, 0, false⟩,
   ⟨10687, 11199, 512, 28, 8, 1, false⟩, ⟨11199, 11711, 512, 27, 9, 0, false⟩,
   ⟨11711, 12223, 512, 26, 6, 0, false⟩, ⟨12223, 12735, 512, 25, 5, 0, false⟩,
   ⟨12735, 13247, 512, 24, 5, 0, false⟩, ⟨13247, 13759, 512, 23, 5, 0, false⟩,
   ⟨13759, 14271, 512, 22, 5, 0, false⟩, ⟨14271, 14783, 512, 21, 5, 0, false⟩,
   ⟨14783, 15295, 512, 20, 4, 0, false⟩, ⟨15295, 15807, 512, 19, 4, 0, false⟩,
   ⟨15807, 16319, 512, 18, 4, 0, false⟩, ⟨16319, 16831, 512, 17, 4, 0, false⟩,
   ⟨16831, 17343, 512, 16, 4, 0, false⟩, ⟨17343, 18367, 512, 15, 7, 0, false⟩,
   ⟨18367, 19391, 512, 13, 6, 0, false⟩, ⟨19391, 20415, 512, 11, 5, 0, false⟩,
   ⟨20415, 21439, 512, 9, 5, 0, false⟩, ⟨21439, 22463, 512, 7, 5, 0, false⟩,
   ⟨22463, 23487, 512, 5, 4, 0, false⟩, ⟨23487, 24576, 512, 3, 3, 0, false⟩]
def pcp015_od5_s2_boxes : List OddFastBox :=
  pcp015_od5_s2_boxes_c0 ++ pcp015_od5_s2_boxes_c1
private theorem pcp015_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 24576 512
      8639 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 24576 512
      3581 512 (pcp015_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_59 <|
  hr
private theorem pcp015_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 24576 512
      8639 512 pcp015_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od5_s2_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp015_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 5 48 1 24576 512
      3581 512 pcp015_od5_s2_boxes = true :=
  pcp015_od5_s2_ok_s0 <|
  pcp015_od5_s2_ok_last

theorem pcp015_od5_s2 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 5
        3581 512 24576 512) :=
  pcp015_oddSeg 5 3581 512 (by decide) 24576 512 (by decide)
    pcp015_od5_s2_boxes rfl pcp015_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
