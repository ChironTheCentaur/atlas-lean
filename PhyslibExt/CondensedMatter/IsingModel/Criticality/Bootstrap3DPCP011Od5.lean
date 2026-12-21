/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_od5_s0_0 :
    pcp011_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_1 :
    pcp011_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_2 :
    pcp011_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_3 :
    pcp011_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_4 :
    pcp011_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_5 :
    pcp011_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_6 :
    pcp011_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_7 :
    pcp011_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_8 :
    pcp011_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_9 :
    pcp011_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_10 :
    pcp011_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_11 :
    pcp011_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_12 :
    pcp011_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_13 :
    pcp011_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_14 :
    pcp011_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_15 :
    pcp011_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_16 :
    pcp011_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_17 :
    pcp011_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_18 :
    pcp011_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_19 :
    pcp011_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_20 :
    pcp011_odBoxOk 5
      ⟨836, 837, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_21 :
    pcp011_odBoxOk 5
      ⟨1674, 1675, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_22 :
    pcp011_odBoxOk 5
      ⟨1675, 1676, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_23 :
    pcp011_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_24 :
    pcp011_odBoxOk 5
      ⟨1677, 1678, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_25 :
    pcp011_odBoxOk 5
      ⟨1678, 1679, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_26 :
    pcp011_odBoxOk 5
      ⟨1679, 1680, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_27 :
    pcp011_odBoxOk 5
      ⟨3360, 3361, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s0_28 :
    pcp011_odBoxOk 5
      ⟨3361, 3362, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
def pcp011_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨98, 99, 16, 42, 12, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 11, 1, true⟩, ⟨201, 202, 32, 42, 12, 1, true⟩,
   ⟨202, 203, 32, 42, 12, 1, true⟩, ⟨203, 204, 32, 42, 13, 1, true⟩,
   ⟨204, 205, 32, 42, 14, 1, true⟩, ⟨410, 411, 64, 42, 12, 1, true⟩,
   ⟨411, 412, 64, 42, 12, 1, true⟩, ⟨412, 413, 64, 42, 12, 1, true⟩,
   ⟨413, 414, 64, 42, 13, 1, true⟩, ⟨414, 415, 64, 42, 14, 1, true⟩,
   ⟨415, 416, 64, 42, 14, 1, true⟩, ⟨832, 833, 128, 42, 14, 1, false⟩,
   ⟨833, 834, 128, 42, 14, 1, false⟩, ⟨834, 835, 128, 42, 14, 1, false⟩,
   ⟨835, 836, 128, 42, 14, 1, false⟩, ⟨836, 837, 128, 42, 15, 1, false⟩,
   ⟨1674, 1675, 256, 48, 14, 1, false⟩, ⟨1675, 1676, 256, 48, 14, 1, false⟩,
   ⟨1676, 1677, 256, 48, 14, 1, false⟩, ⟨1677, 1678, 256, 48, 15, 1, false⟩,
   ⟨1678, 1679, 256, 48, 16, 1, false⟩, ⟨1679, 1680, 256, 48, 16, 1, false⟩,
   ⟨3360, 3361, 512, 48, 16, 1, false⟩, ⟨3361, 3362, 512, 48, 18, 1, false⟩]
theorem pcp011_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 3362 512 96 16 pcp011_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od5_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 5
        96 16 3362 512) :=
  pcp011_oddSeg 5 96 16 (by decide) 3362 512 (by decide)
    pcp011_od5_s0_boxes rfl pcp011_od5_s0_ok

theorem pcp011_od5_s1_0 :
    pcp011_odBoxOk 5
      ⟨1717, 1718, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_1 :
    pcp011_odBoxOk 5
      ⟨1718, 1719, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_2 :
    pcp011_odBoxOk 5
      ⟨1719, 1720, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_3 :
    pcp011_odBoxOk 5
      ⟨1720, 1721, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_4 :
    pcp011_odBoxOk 5
      ⟨1721, 1722, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_5 :
    pcp011_odBoxOk 5
      ⟨1722, 1723, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_6 :
    pcp011_odBoxOk 5
      ⟨1723, 1725, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_7 :
    pcp011_odBoxOk 5
      ⟨1725, 1727, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_8 :
    pcp011_odBoxOk 5
      ⟨1727, 1729, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_9 :
    pcp011_odBoxOk 5
      ⟨1729, 1731, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_10 :
    pcp011_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_11 :
    pcp011_odBoxOk 5
      ⟨1733, 1735, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_12 :
    pcp011_odBoxOk 5
      ⟨1735, 1737, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_13 :
    pcp011_odBoxOk 5
      ⟨1737, 1739, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_14 :
    pcp011_odBoxOk 5
      ⟨1739, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_15 :
    pcp011_odBoxOk 5
      ⟨1741, 1743, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_16 :
    pcp011_odBoxOk 5
      ⟨1743, 1745, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_17 :
    pcp011_odBoxOk 5
      ⟨1745, 1747, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_18 :
    pcp011_odBoxOk 5
      ⟨1747, 1749, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_19 :
    pcp011_odBoxOk 5
      ⟨1749, 1751, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_20 :
    pcp011_odBoxOk 5
      ⟨1751, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_21 :
    pcp011_odBoxOk 5
      ⟨1753, 1755, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_22 :
    pcp011_odBoxOk 5
      ⟨1755, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_23 :
    pcp011_odBoxOk 5
      ⟨1757, 1759, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_24 :
    pcp011_odBoxOk 5
      ⟨1759, 1761, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_25 :
    pcp011_odBoxOk 5
      ⟨1761, 1763, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_26 :
    pcp011_odBoxOk 5
      ⟨1763, 1765, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_27 :
    pcp011_odBoxOk 5
      ⟨1765, 1767, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_28 :
    pcp011_odBoxOk 5
      ⟨1767, 1769, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_29 :
    pcp011_odBoxOk 5
      ⟨1769, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_30 :
    pcp011_odBoxOk 5
      ⟨1771, 1773, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_31 :
    pcp011_odBoxOk 5
      ⟨1773, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_32 :
    pcp011_odBoxOk 5
      ⟨1775, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_33 :
    pcp011_odBoxOk 5
      ⟨1777, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_34 :
    pcp011_odBoxOk 5
      ⟨1779, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_35 :
    pcp011_odBoxOk 5
      ⟨1781, 1783, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_36 :
    pcp011_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_37 :
    pcp011_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_38 :
    pcp011_odBoxOk 5
      ⟨1787, 1789, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_39 :
    pcp011_odBoxOk 5
      ⟨1789, 1791, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_40 :
    pcp011_odBoxOk 5
      ⟨1791, 1793, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_41 :
    pcp011_odBoxOk 5
      ⟨1793, 1794, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_42 :
    pcp011_odBoxOk 5
      ⟨1794, 1795, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_43 :
    pcp011_odBoxOk 5
      ⟨1795, 1796, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_44 :
    pcp011_odBoxOk 5
      ⟨1796, 1797, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_45 :
    pcp011_odBoxOk 5
      ⟨1797, 1798, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_46 :
    pcp011_odBoxOk 5
      ⟨1798, 1799, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_47 :
    pcp011_odBoxOk 5
      ⟨1799, 1800, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_48 :
    pcp011_odBoxOk 5
      ⟨1800, 1801, 256, 47, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_49 :
    pcp011_odBoxOk 5
      ⟨1801, 1802, 256, 47, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_50 :
    pcp011_odBoxOk 5
      ⟨1802, 1803, 256, 47, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_51 :
    pcp011_odBoxOk 5
      ⟨3606, 3607, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_52 :
    pcp011_odBoxOk 5
      ⟨3607, 3608, 512, 47, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_53 :
    pcp011_odBoxOk 5
      ⟨3608, 3609, 512, 47, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s1_54 :
    pcp011_odBoxOk 5
      ⟨7218, 7219, 1024, 47, 20, 2, false⟩ = true := by
  decide +kernel
def pcp011_od5_s1_boxes : List OddFastBox :=
  [⟨1717, 1718, 256, 48, 16, 1, false⟩, ⟨1718, 1719, 256, 48, 15, 1, false⟩,
   ⟨1719, 1720, 256, 48, 15, 1, false⟩, ⟨1720, 1721, 256, 48, 15, 1, false⟩,
   ⟨1721, 1722, 256, 48, 14, 1, false⟩, ⟨1722, 1723, 256, 48, 14, 1, false⟩,
   ⟨1723, 1725, 256, 42, 17, 1, false⟩, ⟨1725, 1727, 256, 42, 16, 1, false⟩,
   ⟨1727, 1729, 256, 42, 15, 1, false⟩, ⟨1729, 1731, 256, 42, 15, 1, false⟩,
   ⟨1731, 1733, 256, 42, 14, 1, false⟩, ⟨1733, 1735, 256, 42, 14, 1, false⟩,
   ⟨1735, 1737, 256, 42, 14, 1, false⟩, ⟨1737, 1739, 256, 42, 14, 1, false⟩,
   ⟨1739, 1741, 256, 42, 14, 1, false⟩, ⟨1741, 1743, 256, 42, 14, 1, false⟩,
   ⟨1743, 1745, 256, 42, 14, 1, false⟩, ⟨1745, 1747, 256, 42, 14, 1, false⟩,
   ⟨1747, 1749, 256, 42, 14, 1, false⟩, ⟨1749, 1751, 256, 42, 14, 1, false⟩,
   ⟨1751, 1753, 256, 42, 14, 1, false⟩, ⟨1753, 1755, 256, 42, 14, 1, false⟩,
   ⟨1755, 1757, 256, 42, 14, 1, false⟩, ⟨1757, 1759, 256, 42, 14, 1, false⟩,
   ⟨1759, 1761, 256, 42, 14, 1, false⟩, ⟨1761, 1763, 256, 42, 14, 1, false⟩,
   ⟨1763, 1765, 256, 42, 14, 1, false⟩, ⟨1765, 1767, 256, 42, 14, 1, false⟩,
   ⟨1767, 1769, 256, 42, 14, 1, false⟩, ⟨1769, 1771, 256, 42, 14, 1, false⟩,
   ⟨1771, 1773, 256, 42, 14, 1, false⟩, ⟨1773, 1775, 256, 42, 14, 1, false⟩,
   ⟨1775, 1777, 256, 42, 14, 1, false⟩, ⟨1777, 1779, 256, 42, 14, 1, false⟩,
   ⟨1779, 1781, 256, 42, 14, 1, false⟩, ⟨1781, 1783, 256, 42, 14, 1, false⟩,
   ⟨1783, 1785, 256, 42, 14, 1, false⟩, ⟨1785, 1787, 256, 42, 14, 1, false⟩,
   ⟨1787, 1789, 256, 42, 15, 1, false⟩, ⟨1789, 1791, 256, 42, 15, 1, false⟩,
   ⟨1791, 1793, 256, 42, 16, 1, false⟩, ⟨1793, 1794, 256, 47, 14, 1, false⟩,
   ⟨1794, 1795, 256, 47, 14, 1, false⟩, ⟨1795, 1796, 256, 47, 14, 1, false⟩,
   ⟨1796, 1797, 256, 47, 14, 1, false⟩, ⟨1797, 1798, 256, 47, 15, 1, false⟩,
   ⟨1798, 1799, 256, 47, 15, 1, false⟩, ⟨1799, 1800, 256, 47, 15, 1, false⟩,
   ⟨1800, 1801, 256, 47, 16, 1, false⟩, ⟨1801, 1802, 256, 47, 16, 1, false⟩,
   ⟨1802, 1803, 256, 47, 17, 1, false⟩, ⟨3606, 3607, 512, 47, 16, 1, false⟩,
   ⟨3607, 3608, 512, 47, 17, 1, false⟩, ⟨3608, 3609, 512, 47, 18, 2, false⟩,
   ⟨7218, 7219, 1024, 47, 20, 2, false⟩]
theorem pcp011_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 7219 1024 1717 256 pcp011_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od5_s1 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 5
        1717 256 7219 1024) :=
  pcp011_oddSeg 5 1717 256 (by decide) 7219 1024 (by decide)
    pcp011_od5_s1_boxes rfl pcp011_od5_s1_ok

theorem pcp011_od5_s2_0 :
    pcp011_odBoxOk 5
      ⟨7363, 7365, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_1 :
    pcp011_odBoxOk 5
      ⟨7365, 7369, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_2 :
    pcp011_odBoxOk 5
      ⟨7369, 7373, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_3 :
    pcp011_odBoxOk 5
      ⟨7373, 7381, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_4 :
    pcp011_odBoxOk 5
      ⟨7381, 7389, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_5 :
    pcp011_odBoxOk 5
      ⟨7389, 7397, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_6 :
    pcp011_odBoxOk 5
      ⟨7397, 7405, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_7 :
    pcp011_odBoxOk 5
      ⟨7405, 7413, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_8 :
    pcp011_odBoxOk 5
      ⟨7413, 7421, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_9 :
    pcp011_odBoxOk 5
      ⟨7421, 7429, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_10 :
    pcp011_odBoxOk 5
      ⟨7429, 7437, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_11 :
    pcp011_odBoxOk 5
      ⟨7437, 7445, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_12 :
    pcp011_odBoxOk 5
      ⟨7445, 7453, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_13 :
    pcp011_odBoxOk 5
      ⟨7453, 7469, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_14 :
    pcp011_odBoxOk 5
      ⟨7469, 7485, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_15 :
    pcp011_odBoxOk 5
      ⟨7485, 7501, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_16 :
    pcp011_odBoxOk 5
      ⟨7501, 7517, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_17 :
    pcp011_odBoxOk 5
      ⟨7517, 7533, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_18 :
    pcp011_odBoxOk 5
      ⟨7533, 7549, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_19 :
    pcp011_odBoxOk 5
      ⟨7549, 7565, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_20 :
    pcp011_odBoxOk 5
      ⟨7565, 7581, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_21 :
    pcp011_odBoxOk 5
      ⟨7581, 7597, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_22 :
    pcp011_odBoxOk 5
      ⟨7597, 7613, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_23 :
    pcp011_odBoxOk 5
      ⟨7613, 7629, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_24 :
    pcp011_odBoxOk 5
      ⟨7629, 7645, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_25 :
    pcp011_odBoxOk 5
      ⟨7645, 7661, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_26 :
    pcp011_odBoxOk 5
      ⟨7661, 7693, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_27 :
    pcp011_odBoxOk 5
      ⟨7693, 7725, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_28 :
    pcp011_odBoxOk 5
      ⟨7725, 7757, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_29 :
    pcp011_odBoxOk 5
      ⟨7757, 7789, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_30 :
    pcp011_odBoxOk 5
      ⟨7789, 7821, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_31 :
    pcp011_odBoxOk 5
      ⟨7821, 7853, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_32 :
    pcp011_odBoxOk 5
      ⟨7853, 7885, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_33 :
    pcp011_odBoxOk 5
      ⟨7885, 7917, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_34 :
    pcp011_odBoxOk 5
      ⟨7917, 7949, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_35 :
    pcp011_odBoxOk 5
      ⟨7949, 7981, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_36 :
    pcp011_odBoxOk 5
      ⟨7981, 8013, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_37 :
    pcp011_odBoxOk 5
      ⟨8013, 8045, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_38 :
    pcp011_odBoxOk 5
      ⟨8045, 8077, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_39 :
    pcp011_odBoxOk 5
      ⟨8077, 8109, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_40 :
    pcp011_odBoxOk 5
      ⟨8109, 8173, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_41 :
    pcp011_odBoxOk 5
      ⟨8173, 8237, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_42 :
    pcp011_odBoxOk 5
      ⟨8237, 8301, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_43 :
    pcp011_odBoxOk 5
      ⟨8301, 8365, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_44 :
    pcp011_odBoxOk 5
      ⟨8365, 8429, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_45 :
    pcp011_odBoxOk 5
      ⟨8429, 8493, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_46 :
    pcp011_odBoxOk 5
      ⟨8493, 8557, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_47 :
    pcp011_odBoxOk 5
      ⟨8557, 8621, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_48 :
    pcp011_odBoxOk 5
      ⟨8621, 8685, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_49 :
    pcp011_odBoxOk 5
      ⟨8685, 8749, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_50 :
    pcp011_odBoxOk 5
      ⟨8749, 8813, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_51 :
    pcp011_odBoxOk 5
      ⟨8813, 8877, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_52 :
    pcp011_odBoxOk 5
      ⟨8877, 8941, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_53 :
    pcp011_odBoxOk 5
      ⟨8941, 9005, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_54 :
    pcp011_odBoxOk 5
      ⟨9005, 9069, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_55 :
    pcp011_odBoxOk 5
      ⟨9069, 9133, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_56 :
    pcp011_odBoxOk 5
      ⟨9133, 9197, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_57 :
    pcp011_odBoxOk 5
      ⟨9197, 9261, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_58 :
    pcp011_odBoxOk 5
      ⟨9261, 9389, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_59 :
    pcp011_odBoxOk 5
      ⟨9389, 9517, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_60 :
    pcp011_odBoxOk 5
      ⟨9517, 9645, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_61 :
    pcp011_odBoxOk 5
      ⟨9645, 9773, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_62 :
    pcp011_odBoxOk 5
      ⟨9773, 9901, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_63 :
    pcp011_odBoxOk 5
      ⟨9901, 10029, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_64 :
    pcp011_odBoxOk 5
      ⟨10029, 10157, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_65 :
    pcp011_odBoxOk 5
      ⟨10157, 10285, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_66 :
    pcp011_odBoxOk 5
      ⟨10285, 10413, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_67 :
    pcp011_odBoxOk 5
      ⟨10413, 10541, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_68 :
    pcp011_odBoxOk 5
      ⟨10541, 10669, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_69 :
    pcp011_odBoxOk 5
      ⟨10669, 10797, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_70 :
    pcp011_odBoxOk 5
      ⟨10797, 10925, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_71 :
    pcp011_odBoxOk 5
      ⟨10925, 11053, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_72 :
    pcp011_odBoxOk 5
      ⟨11053, 11181, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_73 :
    pcp011_odBoxOk 5
      ⟨11181, 11309, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_74 :
    pcp011_odBoxOk 5
      ⟨11309, 11437, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_75 :
    pcp011_odBoxOk 5
      ⟨11437, 11565, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_76 :
    pcp011_odBoxOk 5
      ⟨11565, 11693, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_77 :
    pcp011_odBoxOk 5
      ⟨11693, 11821, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_78 :
    pcp011_odBoxOk 5
      ⟨11821, 11949, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_79 :
    pcp011_odBoxOk 5
      ⟨11949, 12077, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_80 :
    pcp011_odBoxOk 5
      ⟨12077, 12205, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_81 :
    pcp011_odBoxOk 5
      ⟨12205, 12333, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_82 :
    pcp011_odBoxOk 5
      ⟨12333, 12461, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_83 :
    pcp011_odBoxOk 5
      ⟨12461, 12717, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_84 :
    pcp011_odBoxOk 5
      ⟨12717, 12973, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_85 :
    pcp011_odBoxOk 5
      ⟨12973, 13229, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_86 :
    pcp011_odBoxOk 5
      ⟨13229, 13485, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_87 :
    pcp011_odBoxOk 5
      ⟨13485, 13741, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_88 :
    pcp011_odBoxOk 5
      ⟨13741, 13997, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_89 :
    pcp011_odBoxOk 5
      ⟨13997, 14253, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_90 :
    pcp011_odBoxOk 5
      ⟨14253, 14509, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_91 :
    pcp011_odBoxOk 5
      ⟨14509, 14765, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_92 :
    pcp011_odBoxOk 5
      ⟨14765, 15021, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_93 :
    pcp011_odBoxOk 5
      ⟨15021, 15277, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_94 :
    pcp011_odBoxOk 5
      ⟨15277, 15533, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_95 :
    pcp011_odBoxOk 5
      ⟨15533, 15789, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_96 :
    pcp011_odBoxOk 5
      ⟨15789, 16045, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_97 :
    pcp011_odBoxOk 5
      ⟨16045, 16301, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_98 :
    pcp011_odBoxOk 5
      ⟨16301, 16557, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_99 :
    pcp011_odBoxOk 5
      ⟨16557, 16813, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_100 :
    pcp011_odBoxOk 5
      ⟨16813, 17069, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_101 :
    pcp011_odBoxOk 5
      ⟨17069, 17325, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_102 :
    pcp011_odBoxOk 5
      ⟨17325, 17581, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_103 :
    pcp011_odBoxOk 5
      ⟨17581, 17837, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_104 :
    pcp011_odBoxOk 5
      ⟨17837, 18093, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_105 :
    pcp011_odBoxOk 5
      ⟨18093, 18605, 1024, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_106 :
    pcp011_odBoxOk 5
      ⟨18605, 19117, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_107 :
    pcp011_odBoxOk 5
      ⟨19117, 19629, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_108 :
    pcp011_odBoxOk 5
      ⟨19629, 20141, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_109 :
    pcp011_odBoxOk 5
      ⟨20141, 20653, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_110 :
    pcp011_odBoxOk 5
      ⟨20653, 21165, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_111 :
    pcp011_odBoxOk 5
      ⟨21165, 21677, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_112 :
    pcp011_odBoxOk 5
      ⟨21677, 22189, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_113 :
    pcp011_odBoxOk 5
      ⟨22189, 22701, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_114 :
    pcp011_odBoxOk 5
      ⟨22701, 23213, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_115 :
    pcp011_odBoxOk 5
      ⟨23213, 23725, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_116 :
    pcp011_odBoxOk 5
      ⟨23725, 24237, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_117 :
    pcp011_odBoxOk 5
      ⟨24237, 24749, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_118 :
    pcp011_odBoxOk 5
      ⟨24749, 25261, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_119 :
    pcp011_odBoxOk 5
      ⟨25261, 25773, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_120 :
    pcp011_odBoxOk 5
      ⟨25773, 26285, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_121 :
    pcp011_odBoxOk 5
      ⟨26285, 26797, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_122 :
    pcp011_odBoxOk 5
      ⟨26797, 27309, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_123 :
    pcp011_odBoxOk 5
      ⟨27309, 28333, 1024, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_124 :
    pcp011_odBoxOk 5
      ⟨28333, 29357, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_125 :
    pcp011_odBoxOk 5
      ⟨29357, 30381, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_126 :
    pcp011_odBoxOk 5
      ⟨30381, 31405, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_127 :
    pcp011_odBoxOk 5
      ⟨31405, 32429, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_128 :
    pcp011_odBoxOk 5
      ⟨32429, 33453, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_129 :
    pcp011_odBoxOk 5
      ⟨33453, 34477, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_130 :
    pcp011_odBoxOk 5
      ⟨34477, 35501, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_131 :
    pcp011_odBoxOk 5
      ⟨35501, 36525, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_132 :
    pcp011_odBoxOk 5
      ⟨36525, 37549, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_133 :
    pcp011_odBoxOk 5
      ⟨37549, 38573, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_134 :
    pcp011_odBoxOk 5
      ⟨38573, 39597, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_135 :
    pcp011_odBoxOk 5
      ⟨39597, 40621, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_136 :
    pcp011_odBoxOk 5
      ⟨40621, 41645, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_137 :
    pcp011_odBoxOk 5
      ⟨41645, 42669, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_138 :
    pcp011_odBoxOk 5
      ⟨42669, 43693, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_139 :
    pcp011_odBoxOk 5
      ⟨43693, 44717, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_140 :
    pcp011_odBoxOk 5
      ⟨44717, 45741, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_141 :
    pcp011_odBoxOk 5
      ⟨45741, 46765, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_142 :
    pcp011_odBoxOk 5
      ⟨46765, 48813, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od5_s2_143 :
    pcp011_odBoxOk 5
      ⟨48813, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7363, 7365, 1024, 47, 14, 1, false⟩, ⟨7365, 7369, 1024, 47, 14, 1, false⟩,
   ⟨7369, 7373, 1024, 47, 14, 1, false⟩, ⟨7373, 7381, 1024, 41, 16, 1, false⟩,
   ⟨7381, 7389, 1024, 41, 15, 1, false⟩, ⟨7389, 7397, 1024, 41, 14, 1, false⟩,
   ⟨7397, 7405, 1024, 41, 14, 1, false⟩, ⟨7405, 7413, 1024, 41, 14, 1, false⟩,
   ⟨7413, 7421, 1024, 41, 13, 1, false⟩, ⟨7421, 7429, 1024, 41, 13, 1, false⟩,
   ⟨7429, 7437, 1024, 41, 13, 1, false⟩, ⟨7437, 7445, 1024, 41, 13, 1, false⟩,
   ⟨7445, 7453, 1024, 41, 12, 1, false⟩, ⟨7453, 7469, 1024, 41, 15, 1, false⟩,
   ⟨7469, 7485, 1024, 41, 14, 1, false⟩, ⟨7485, 7501, 1024, 41, 13, 1, false⟩,
   ⟨7501, 7517, 1024, 41, 12, 1, false⟩, ⟨7517, 7533, 1024, 41, 12, 1, false⟩,
   ⟨7533, 7549, 1024, 41, 12, 1, false⟩, ⟨7549, 7565, 1024, 41, 12, 1, false⟩,
   ⟨7565, 7581, 1024, 41, 12, 1, false⟩, ⟨7581, 7597, 1024, 41, 12, 1, false⟩,
   ⟨7597, 7613, 1024, 41, 11, 1, false⟩, ⟨7613, 7629, 1024, 41, 11, 1, false⟩,
   ⟨7629, 7645, 1024, 41, 11, 1, false⟩, ⟨7645, 7661, 1024, 41, 11, 1, false⟩,
   ⟨7661, 7693, 1024, 41, 13, 1, false⟩, ⟨7693, 7725, 1024, 41, 12, 1, false⟩,
   ⟨7725, 7757, 1024, 41, 12, 1, false⟩, ⟨7757, 7789, 1024, 41, 11, 1, false⟩,
   ⟨7789, 7821, 1024, 41, 11, 1, false⟩, ⟨7821, 7853, 1024, 41, 10, 1, false⟩,
   ⟨7853, 7885, 1024, 41, 10, 1, false⟩, ⟨7885, 7917, 1024, 41, 10, 1, false⟩,
   ⟨7917, 7949, 1024, 41, 10, 1, false⟩, ⟨7949, 7981, 1024, 41, 10, 1, false⟩,
   ⟨7981, 8013, 1024, 41, 10, 1, false⟩, ⟨8013, 8045, 1024, 41, 10, 1, false⟩,
   ⟨8045, 8077, 1024, 41, 9, 1, false⟩, ⟨8077, 8109, 1024, 41, 9, 1, false⟩,
   ⟨8109, 8173, 1024, 41, 12, 1, false⟩, ⟨8173, 8237, 1024, 41, 11, 1, false⟩,
   ⟨8237, 8301, 1024, 40, 10, 1, false⟩, ⟨8301, 8365, 1024, 40, 10, 1, false⟩,
   ⟨8365, 8429, 1024, 40, 9, 1, false⟩, ⟨8429, 8493, 1024, 40, 9, 1, false⟩,
   ⟨8493, 8557, 1024, 40, 9, 1, false⟩, ⟨8557, 8621, 1024, 40, 9, 1, false⟩,
   ⟨8621, 8685, 1024, 40, 9, 1, false⟩, ⟨8685, 8749, 1024, 40, 8, 1, false⟩,
   ⟨8749, 8813, 1024, 40, 8, 1, false⟩, ⟨8813, 8877, 1024, 40, 8, 1, false⟩,
   ⟨8877, 8941, 1024, 40, 8, 1, false⟩, ⟨8941, 9005, 1024, 40, 8, 1, false⟩,
   ⟨9005, 9069, 1024, 40, 8, 1, false⟩, ⟨9069, 9133, 1024, 40, 8, 1, false⟩,
   ⟨9133, 9197, 1024, 40, 7, 1, false⟩, ⟨9197, 9261, 1024, 40, 7, 1, false⟩,
   ⟨9261, 9389, 1024, 39, 10, 1, false⟩, ⟨9389, 9517, 1024, 39, 9, 1, false⟩]
def pcp011_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨9517, 9645, 1024, 39, 9, 1, false⟩, ⟨9645, 9773, 1024, 39, 8, 1, false⟩,
   ⟨9773, 9901, 1024, 39, 8, 1, false⟩, ⟨9901, 10029, 1024, 39, 8, 1, false⟩,
   ⟨10029, 10157, 1024, 39, 7, 1, false⟩, ⟨10157, 10285, 1024, 39, 7, 1, false⟩,
   ⟨10285, 10413, 1024, 38, 7, 1, false⟩, ⟨10413, 10541, 1024, 38, 7, 1, false⟩,
   ⟨10541, 10669, 1024, 38, 7, 1, false⟩, ⟨10669, 10797, 1024, 38, 7, 1, false⟩,
   ⟨10797, 10925, 1024, 38, 7, 1, false⟩, ⟨10925, 11053, 1024, 38, 7, 1, false⟩,
   ⟨11053, 11181, 1024, 38, 7, 1, false⟩, ⟨11181, 11309, 1024, 38, 7, 1, false⟩,
   ⟨11309, 11437, 1024, 37, 7, 1, false⟩, ⟨11437, 11565, 1024, 37, 6, 1, false⟩,
   ⟨11565, 11693, 1024, 37, 6, 1, false⟩, ⟨11693, 11821, 1024, 37, 6, 1, false⟩,
   ⟨11821, 11949, 1024, 37, 6, 1, false⟩, ⟨11949, 12077, 1024, 37, 6, 1, false⟩,
   ⟨12077, 12205, 1024, 37, 6, 1, false⟩, ⟨12205, 12333, 1024, 37, 6, 1, false⟩,
   ⟨12333, 12461, 1024, 36, 6, 1, false⟩, ⟨12461, 12717, 1024, 36, 10, 1, false⟩,
   ⟨12717, 12973, 1024, 36, 8, 1, false⟩, ⟨12973, 13229, 1024, 36, 7, 1, false⟩,
   ⟨13229, 13485, 1024, 36, 7, 1, false⟩, ⟨13485, 13741, 1024, 35, 7, 1, false⟩,
   ⟨13741, 13997, 1024, 35, 7, 1, false⟩, ⟨13997, 14253, 1024, 35, 7, 1, false⟩,
   ⟨14253, 14509, 1024, 35, 6, 1, false⟩, ⟨14509, 14765, 1024, 34, 6, 1, false⟩,
   ⟨14765, 15021, 1024, 34, 6, 1, false⟩, ⟨15021, 15277, 1024, 34, 6, 1, false⟩,
   ⟨15277, 15533, 1024, 34, 6, 1, false⟩, ⟨15533, 15789, 1024, 33, 5, 1, false⟩,
   ⟨15789, 16045, 1024, 33, 5, 1, false⟩, ⟨16045, 16301, 1024, 33, 5, 1, false⟩,
   ⟨16301, 16557, 1024, 33, 5, 1, false⟩, ⟨16557, 16813, 1024, 32, 5, 1, false⟩,
   ⟨16813, 17069, 1024, 32, 5, 1, false⟩, ⟨17069, 17325, 1024, 32, 5, 1, false⟩,
   ⟨17325, 17581, 1024, 32, 5, 1, false⟩, ⟨17581, 17837, 1024, 31, 5, 1, false⟩,
   ⟨17837, 18093, 1024, 31, 5, 1, false⟩, ⟨18093, 18605, 1024, 31, 8, 1, false⟩,
   ⟨18605, 19117, 1024, 30, 7, 1, false⟩, ⟨19117, 19629, 1024, 30, 6, 1, false⟩,
   ⟨19629, 20141, 1024, 29, 6, 1, false⟩, ⟨20141, 20653, 1024, 29, 6, 1, false⟩,
   ⟨20653, 21165, 1024, 28, 7, 0, false⟩, ⟨21165, 21677, 1024, 28, 6, 0, false⟩,
   ⟨21677, 22189, 1024, 27, 6, 0, false⟩, ⟨22189, 22701, 1024, 27, 5, 0, false⟩,
   ⟨22701, 23213, 1024, 26, 5, 0, false⟩, ⟨23213, 23725, 1024, 26, 5, 0, false⟩,
   ⟨23725, 24237, 1024, 25, 5, 0, false⟩, ⟨24237, 24749, 1024, 25, 5, 0, false⟩,
   ⟨24749, 25261, 1024, 24, 5, 0, false⟩, ⟨25261, 25773, 1024, 24, 5, 0, false⟩]
def pcp011_od5_s2_boxes_c2 : List OddFastBox :=
  [⟨25773, 26285, 1024, 23, 5, 0, false⟩, ⟨26285, 26797, 1024, 23, 5, 0, false⟩,
   ⟨26797, 27309, 1024, 22, 4, 0, false⟩, ⟨27309, 28333, 1024, 22, 7, 1, false⟩,
   ⟨28333, 29357, 1024, 21, 7, 0, false⟩, ⟨29357, 30381, 1024, 20, 6, 0, false⟩,
   ⟨30381, 31405, 1024, 19, 6, 0, false⟩, ⟨31405, 32429, 1024, 18, 5, 0, false⟩,
   ⟨32429, 33453, 1024, 17, 5, 0, false⟩, ⟨33453, 34477, 1024, 16, 5, 0, false⟩,
   ⟨34477, 35501, 1024, 15, 5, 0, false⟩, ⟨35501, 36525, 1024, 14, 5, 0, false⟩,
   ⟨36525, 37549, 1024, 13, 5, 0, false⟩, ⟨37549, 38573, 1024, 12, 5, 0, false⟩,
   ⟨38573, 39597, 1024, 11, 5, 0, false⟩, ⟨39597, 40621, 1024, 10, 5, 0, false⟩,
   ⟨40621, 41645, 1024, 9, 5, 0, false⟩, ⟨41645, 42669, 1024, 8, 4, 0, false⟩,
   ⟨42669, 43693, 1024, 7, 4, 0, false⟩, ⟨43693, 44717, 1024, 6, 4, 0, false⟩,
   ⟨44717, 45741, 1024, 5, 4, 0, false⟩, ⟨45741, 46765, 1024, 4, 4, 0, false⟩,
   ⟨46765, 48813, 1024, 3, 3, 0, false⟩, ⟨48813, 49152, 1024, 1, 1, 0, false⟩]
def pcp011_od5_s2_boxes : List OddFastBox :=
  pcp011_od5_s2_boxes_c0 ++ pcp011_od5_s2_boxes_c1 ++ pcp011_od5_s2_boxes_c2
private theorem pcp011_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      9517 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      7363 1024 (pcp011_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_59 <|
  hr
private theorem pcp011_od5_s2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      25773 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      9517 1024 (pcp011_od5_s2_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_119 <|
  hr
private theorem pcp011_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      25773 1024 pcp011_od5_s2_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od5_s2_143 <|
  checkOddSegFast_nil (by decide)
theorem pcp011_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 5 48 1 49152 1024
      7363 1024 pcp011_od5_s2_boxes = true :=
  pcp011_od5_s2_ok_s0 <|
  pcp011_od5_s2_ok_s1 <|
  pcp011_od5_s2_ok_last

theorem pcp011_od5_s2 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 5
        7363 1024 49152 1024) :=
  pcp011_oddSeg 5 7363 1024 (by decide) 49152 1024 (by decide)
    pcp011_od5_s2_boxes rfl pcp011_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
