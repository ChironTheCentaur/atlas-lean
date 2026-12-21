/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP067Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[2481/2000,2499/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp067_od2_s0_0 :
    pcp067_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_1 :
    pcp067_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_2 :
    pcp067_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_3 :
    pcp067_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_4 :
    pcp067_odBoxOk 2
      ⟨408, 409, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_5 :
    pcp067_odBoxOk 2
      ⟨818, 819, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s0_6 :
    pcp067_odBoxOk 2
      ⟨1638, 1639, 512, 51, 17, 5, true⟩ = true := by
  decide +kernel
def pcp067_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 4, true⟩, ⟨408, 409, 128, 45, 13, 4, true⟩,
   ⟨818, 819, 256, 51, 14, 4, true⟩, ⟨1638, 1639, 512, 51, 17, 5, true⟩]
theorem pcp067_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 2 48 1 1639 512 48 16 pcp067_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od2_s0 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 2
        48 16 1639 512) :=
  pcp067_oddSeg 2 48 16 (by decide) 1639 512 (by decide)
    pcp067_od2_s0_boxes rfl pcp067_od2_s0_ok

theorem pcp067_od2_s1_0 :
    pcp067_odBoxOk 2
      ⟨1751, 1753, 512, 51, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_1 :
    pcp067_odBoxOk 2
      ⟨1753, 1757, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_2 :
    pcp067_odBoxOk 2
      ⟨1757, 1765, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_3 :
    pcp067_odBoxOk 2
      ⟨1765, 1781, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_4 :
    pcp067_odBoxOk 2
      ⟨1781, 1813, 512, 45, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_5 :
    pcp067_odBoxOk 2
      ⟨1813, 1829, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_6 :
    pcp067_odBoxOk 2
      ⟨1829, 1845, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_7 :
    pcp067_odBoxOk 2
      ⟨1845, 1861, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_8 :
    pcp067_odBoxOk 2
      ⟨1861, 1893, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_9 :
    pcp067_odBoxOk 2
      ⟨1893, 1925, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_10 :
    pcp067_odBoxOk 2
      ⟨1925, 1957, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_11 :
    pcp067_odBoxOk 2
      ⟨1957, 1989, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_12 :
    pcp067_odBoxOk 2
      ⟨1989, 2021, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_13 :
    pcp067_odBoxOk 2
      ⟨2021, 2053, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_14 :
    pcp067_odBoxOk 2
      ⟨2053, 2085, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_15 :
    pcp067_odBoxOk 2
      ⟨2085, 2117, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_16 :
    pcp067_odBoxOk 2
      ⟨2117, 2149, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_17 :
    pcp067_odBoxOk 2
      ⟨2149, 2181, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_18 :
    pcp067_odBoxOk 2
      ⟨2181, 2213, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_19 :
    pcp067_odBoxOk 2
      ⟨2213, 2245, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_20 :
    pcp067_odBoxOk 2
      ⟨2245, 2277, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_21 :
    pcp067_odBoxOk 2
      ⟨2277, 2309, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_22 :
    pcp067_odBoxOk 2
      ⟨2309, 2341, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_23 :
    pcp067_odBoxOk 2
      ⟨2341, 2373, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_24 :
    pcp067_odBoxOk 2
      ⟨2373, 2405, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_25 :
    pcp067_odBoxOk 2
      ⟨2405, 2437, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_26 :
    pcp067_odBoxOk 2
      ⟨2437, 2469, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_27 :
    pcp067_odBoxOk 2
      ⟨2469, 2501, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_28 :
    pcp067_odBoxOk 2
      ⟨2501, 2517, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_29 :
    pcp067_odBoxOk 2
      ⟨2517, 2533, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_30 :
    pcp067_odBoxOk 2
      ⟨2533, 2549, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_31 :
    pcp067_odBoxOk 2
      ⟨2549, 2565, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_32 :
    pcp067_odBoxOk 2
      ⟨2565, 2581, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_33 :
    pcp067_odBoxOk 2
      ⟨2581, 2589, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_34 :
    pcp067_odBoxOk 2
      ⟨2589, 2597, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_35 :
    pcp067_odBoxOk 2
      ⟨2597, 2605, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_36 :
    pcp067_odBoxOk 2
      ⟨2605, 2609, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_37 :
    pcp067_odBoxOk 2
      ⟨2609, 2613, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_38 :
    pcp067_odBoxOk 2
      ⟨2613, 2615, 512, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_39 :
    pcp067_odBoxOk 2
      ⟨2615, 2617, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s1_40 :
    pcp067_odBoxOk 2
      ⟨5234, 5235, 1024, 49, 21, 2, false⟩ = true := by
  decide +kernel
def pcp067_od2_s1_boxes : List OddFastBox :=
  [⟨1751, 1753, 512, 51, 15, 1, true⟩, ⟨1753, 1757, 512, 45, 14, 1, true⟩,
   ⟨1757, 1765, 512, 45, 13, 1, true⟩, ⟨1765, 1781, 512, 45, 13, 1, true⟩,
   ⟨1781, 1813, 512, 45, 14, 5, true⟩, ⟨1813, 1829, 512, 45, 11, 1, false⟩,
   ⟨1829, 1845, 512, 45, 11, 1, false⟩, ⟨1845, 1861, 512, 45, 11, 1, false⟩,
   ⟨1861, 1893, 512, 45, 14, 1, false⟩, ⟨1893, 1925, 512, 45, 11, 1, false⟩,
   ⟨1925, 1957, 512, 45, 11, 1, false⟩, ⟨1957, 1989, 512, 45, 10, 1, false⟩,
   ⟨1989, 2021, 512, 45, 10, 1, false⟩, ⟨2021, 2053, 512, 45, 10, 1, false⟩,
   ⟨2053, 2085, 512, 44, 10, 1, false⟩, ⟨2085, 2117, 512, 44, 10, 1, false⟩,
   ⟨2117, 2149, 512, 44, 10, 1, false⟩, ⟨2149, 2181, 512, 44, 10, 1, false⟩,
   ⟨2181, 2213, 512, 44, 10, 1, false⟩, ⟨2213, 2245, 512, 44, 10, 1, false⟩,
   ⟨2245, 2277, 512, 44, 10, 1, false⟩, ⟨2277, 2309, 512, 44, 10, 1, false⟩,
   ⟨2309, 2341, 512, 44, 10, 1, false⟩, ⟨2341, 2373, 512, 44, 10, 1, false⟩,
   ⟨2373, 2405, 512, 44, 10, 1, false⟩, ⟨2405, 2437, 512, 44, 11, 1, false⟩,
   ⟨2437, 2469, 512, 44, 11, 1, false⟩, ⟨2469, 2501, 512, 44, 12, 1, false⟩,
   ⟨2501, 2517, 512, 44, 11, 1, false⟩, ⟨2517, 2533, 512, 44, 11, 1, false⟩,
   ⟨2533, 2549, 512, 44, 11, 1, false⟩, ⟨2549, 2565, 512, 44, 12, 1, false⟩,
   ⟨2565, 2581, 512, 43, 13, 1, false⟩, ⟨2581, 2589, 512, 43, 13, 1, false⟩,
   ⟨2589, 2597, 512, 43, 13, 1, false⟩, ⟨2597, 2605, 512, 43, 14, 1, false⟩,
   ⟨2605, 2609, 512, 43, 14, 1, false⟩, ⟨2609, 2613, 512, 43, 15, 1, false⟩,
   ⟨2613, 2615, 512, 49, 15, 2, false⟩, ⟨2615, 2617, 512, 49, 17, 2, false⟩,
   ⟨5234, 5235, 1024, 49, 21, 2, false⟩]
theorem pcp067_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 2 48 1 5235 1024 1751 512 pcp067_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s1_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od2_s1 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 2
        1751 512 5235 1024) :=
  pcp067_oddSeg 2 1751 512 (by decide) 5235 1024 (by decide)
    pcp067_od2_s1_boxes rfl pcp067_od2_s1_ok

theorem pcp067_od2_s2_0 :
    pcp067_odBoxOk 2
      ⟨5315, 5317, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_1 :
    pcp067_odBoxOk 2
      ⟨5317, 5321, 1024, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_2 :
    pcp067_odBoxOk 2
      ⟨5321, 5329, 1024, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_3 :
    pcp067_odBoxOk 2
      ⟨5329, 5345, 1024, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_4 :
    pcp067_odBoxOk 2
      ⟨5345, 5361, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_5 :
    pcp067_odBoxOk 2
      ⟨5361, 5393, 1024, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_6 :
    pcp067_odBoxOk 2
      ⟨5393, 5425, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_7 :
    pcp067_odBoxOk 2
      ⟨5425, 5457, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_8 :
    pcp067_odBoxOk 2
      ⟨5457, 5489, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_9 :
    pcp067_odBoxOk 2
      ⟨5489, 5553, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_10 :
    pcp067_odBoxOk 2
      ⟨5553, 5617, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_11 :
    pcp067_odBoxOk 2
      ⟨5617, 5681, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_12 :
    pcp067_odBoxOk 2
      ⟨5681, 5745, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_13 :
    pcp067_odBoxOk 2
      ⟨5745, 5809, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_14 :
    pcp067_odBoxOk 2
      ⟨5809, 5873, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_15 :
    pcp067_odBoxOk 2
      ⟨5873, 6001, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_16 :
    pcp067_odBoxOk 2
      ⟨6001, 6129, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_17 :
    pcp067_odBoxOk 2
      ⟨6129, 6257, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_18 :
    pcp067_odBoxOk 2
      ⟨6257, 6385, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_19 :
    pcp067_odBoxOk 2
      ⟨6385, 6513, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_20 :
    pcp067_odBoxOk 2
      ⟨6513, 6641, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_21 :
    pcp067_odBoxOk 2
      ⟨6641, 6769, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_22 :
    pcp067_odBoxOk 2
      ⟨6769, 7025, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_23 :
    pcp067_odBoxOk 2
      ⟨7025, 7281, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_24 :
    pcp067_odBoxOk 2
      ⟨7281, 7537, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_25 :
    pcp067_odBoxOk 2
      ⟨7537, 7793, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_26 :
    pcp067_odBoxOk 2
      ⟨7793, 8049, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_27 :
    pcp067_odBoxOk 2
      ⟨8049, 8305, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_28 :
    pcp067_odBoxOk 2
      ⟨8305, 8561, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_29 :
    pcp067_odBoxOk 2
      ⟨8561, 8817, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_30 :
    pcp067_odBoxOk 2
      ⟨8817, 9073, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_31 :
    pcp067_odBoxOk 2
      ⟨9073, 9329, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_32 :
    pcp067_odBoxOk 2
      ⟨9329, 9585, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_33 :
    pcp067_odBoxOk 2
      ⟨9585, 10097, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_34 :
    pcp067_odBoxOk 2
      ⟨10097, 10609, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_35 :
    pcp067_odBoxOk 2
      ⟨10609, 11121, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_36 :
    pcp067_odBoxOk 2
      ⟨11121, 11633, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_37 :
    pcp067_odBoxOk 2
      ⟨11633, 12145, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_38 :
    pcp067_odBoxOk 2
      ⟨12145, 12657, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_39 :
    pcp067_odBoxOk 2
      ⟨12657, 13169, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_40 :
    pcp067_odBoxOk 2
      ⟨13169, 13681, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_41 :
    pcp067_odBoxOk 2
      ⟨13681, 14193, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_42 :
    pcp067_odBoxOk 2
      ⟨14193, 14705, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_43 :
    pcp067_odBoxOk 2
      ⟨14705, 15217, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_44 :
    pcp067_odBoxOk 2
      ⟨15217, 16241, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_45 :
    pcp067_odBoxOk 2
      ⟨16241, 17265, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_46 :
    pcp067_odBoxOk 2
      ⟨17265, 18289, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_47 :
    pcp067_odBoxOk 2
      ⟨18289, 19313, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_48 :
    pcp067_odBoxOk 2
      ⟨19313, 20337, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_49 :
    pcp067_odBoxOk 2
      ⟨20337, 21361, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_50 :
    pcp067_odBoxOk 2
      ⟨21361, 22385, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_51 :
    pcp067_odBoxOk 2
      ⟨22385, 23409, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_52 :
    pcp067_odBoxOk 2
      ⟨23409, 24433, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_53 :
    pcp067_odBoxOk 2
      ⟨24433, 26481, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_54 :
    pcp067_odBoxOk 2
      ⟨26481, 28529, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_55 :
    pcp067_odBoxOk 2
      ⟨28529, 30577, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_56 :
    pcp067_odBoxOk 2
      ⟨30577, 32625, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_57 :
    pcp067_odBoxOk 2
      ⟨32625, 34673, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_58 :
    pcp067_odBoxOk 2
      ⟨34673, 36721, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_59 :
    pcp067_odBoxOk 2
      ⟨36721, 38769, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_60 :
    pcp067_odBoxOk 2
      ⟨38769, 40817, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_61 :
    pcp067_odBoxOk 2
      ⟨40817, 42865, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_62 :
    pcp067_odBoxOk 2
      ⟨42865, 46961, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp067_od2_s2_63 :
    pcp067_odBoxOk 2
      ⟨46961, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp067_od2_s2_boxes : List OddFastBox :=
  [⟨5315, 5317, 1024, 49, 18, 2, false⟩, ⟨5317, 5321, 1024, 49, 15, 2, false⟩,
   ⟨5321, 5329, 1024, 43, 15, 2, false⟩, ⟨5329, 5345, 1024, 43, 14, 2, false⟩,
   ⟨5345, 5361, 1024, 43, 13, 1, false⟩, ⟨5361, 5393, 1024, 43, 14, 2, false⟩,
   ⟨5393, 5425, 1024, 43, 13, 1, false⟩, ⟨5425, 5457, 1024, 43, 11, 1, false⟩,
   ⟨5457, 5489, 1024, 43, 11, 1, false⟩, ⟨5489, 5553, 1024, 43, 13, 1, false⟩,
   ⟨5553, 5617, 1024, 43, 11, 1, false⟩, ⟨5617, 5681, 1024, 43, 10, 1, false⟩,
   ⟨5681, 5745, 1024, 43, 10, 1, false⟩, ⟨5745, 5809, 1024, 43, 9, 1, false⟩,
   ⟨5809, 5873, 1024, 43, 9, 1, false⟩, ⟨5873, 6001, 1024, 43, 10, 1, false⟩,
   ⟨6001, 6129, 1024, 43, 9, 1, false⟩, ⟨6129, 6257, 1024, 43, 9, 1, false⟩,
   ⟨6257, 6385, 1024, 42, 8, 1, false⟩, ⟨6385, 6513, 1024, 42, 8, 1, false⟩,
   ⟨6513, 6641, 1024, 42, 7, 1, false⟩, ⟨6641, 6769, 1024, 42, 7, 1, false⟩,
   ⟨6769, 7025, 1024, 42, 10, 1, false⟩, ⟨7025, 7281, 1024, 42, 8, 1, false⟩,
   ⟨7281, 7537, 1024, 41, 7, 1, false⟩, ⟨7537, 7793, 1024, 41, 7, 1, false⟩,
   ⟨7793, 8049, 1024, 41, 7, 1, false⟩, ⟨8049, 8305, 1024, 41, 6, 1, false⟩,
   ⟨8305, 8561, 1024, 40, 6, 1, false⟩, ⟨8561, 8817, 1024, 40, 6, 1, false⟩,
   ⟨8817, 9073, 1024, 40, 6, 1, false⟩, ⟨9073, 9329, 1024, 40, 5, 1, false⟩,
   ⟨9329, 9585, 1024, 39, 5, 1, false⟩, ⟨9585, 10097, 1024, 39, 8, 1, false⟩,
   ⟨10097, 10609, 1024, 39, 7, 1, false⟩, ⟨10609, 11121, 1024, 38, 6, 1, false⟩,
   ⟨11121, 11633, 1024, 38, 6, 1, false⟩, ⟨11633, 12145, 1024, 37, 5, 1, false⟩,
   ⟨12145, 12657, 1024, 37, 5, 1, false⟩, ⟨12657, 13169, 1024, 36, 5, 1, false⟩,
   ⟨13169, 13681, 1024, 36, 5, 1, false⟩, ⟨13681, 14193, 1024, 35, 5, 1, false⟩,
   ⟨14193, 14705, 1024, 35, 6, 0, false⟩, ⟨14705, 15217, 1024, 34, 5, 0, false⟩,
   ⟨15217, 16241, 1024, 34, 7, 1, false⟩, ⟨16241, 17265, 1024, 33, 6, 1, false⟩,
   ⟨17265, 18289, 1024, 32, 6, 0, false⟩, ⟨18289, 19313, 1024, 31, 5, 0, false⟩,
   ⟨19313, 20337, 1024, 30, 5, 0, false⟩, ⟨20337, 21361, 1024, 29, 5, 0, false⟩,
   ⟨21361, 22385, 1024, 28, 4, 0, false⟩, ⟨22385, 23409, 1024, 27, 4, 0, false⟩,
   ⟨23409, 24433, 1024, 26, 4, 0, false⟩, ⟨24433, 26481, 1024, 25, 7, 1, false⟩,
   ⟨26481, 28529, 1024, 23, 6, 0, false⟩, ⟨28529, 30577, 1024, 21, 5, 0, false⟩,
   ⟨30577, 32625, 1024, 19, 5, 0, false⟩, ⟨32625, 34673, 1024, 17, 5, 0, false⟩,
   ⟨34673, 36721, 1024, 15, 4, 0, false⟩, ⟨36721, 38769, 1024, 13, 4, 0, false⟩,
   ⟨38769, 40817, 1024, 11, 4, 0, false⟩, ⟨40817, 42865, 1024, 9, 4, 0, false⟩,
   ⟨42865, 46961, 1024, 7, 6, 0, false⟩, ⟨46961, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp067_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp067_pPos pcp067_pNeg pcp067_pPosCol pcp067_pNegCol
      5170 5184 12405 12495 10000 2 48 1 49152 1024 5315 1024 pcp067_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp067_od2_s2_63 <|
  checkOddSegFast_nil (by decide)

theorem pcp067_od2_s2 :
    OnRect 5170 5184 12405 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp067_alpha 48 1 2
        5315 1024 49152 1024) :=
  pcp067_oddSeg 2 5315 1024 (by decide) 49152 1024 (by decide)
    pcp067_od2_s2_boxes rfl pcp067_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
