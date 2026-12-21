/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP052Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[257/200,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp052_od2_s0_0 :
    pcp052_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_1 :
    pcp052_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_2 :
    pcp052_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_3 :
    pcp052_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_4 :
    pcp052_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_5 :
    pcp052_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_6 :
    pcp052_odBoxOk 2
      ⟨212, 213, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_7 :
    pcp052_odBoxOk 2
      ⟨213, 214, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_8 :
    pcp052_odBoxOk 2
      ⟨428, 429, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_9 :
    pcp052_odBoxOk 2
      ⟨858, 859, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od2_s0_10 :
    pcp052_odBoxOk 2
      ⟨1718, 1719, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp052_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 13, 4, true⟩, ⟨104, 105, 32, 45, 13, 1, true⟩,
   ⟨105, 106, 32, 45, 13, 1, true⟩, ⟨212, 213, 64, 45, 13, 1, true⟩,
   ⟨213, 214, 64, 45, 15, 1, true⟩, ⟨428, 429, 128, 45, 17, 1, true⟩,
   ⟨858, 859, 256, 51, 15, 4, true⟩, ⟨1718, 1719, 512, 51, 16, 4, true⟩]
theorem pcp052_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 2 48 1 1719 512 48 16 pcp052_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od2_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 2
        48 16 1719 512) :=
  pcp052_oddSeg 2 48 16 (by decide) 1719 512 (by decide)
    pcp052_od2_s0_boxes rfl pcp052_od2_s0_ok

theorem pcp052_od2_s1_0 :
    pcp052_odBoxOk 2
      ⟨1855, 1857, 512, 51, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_1 :
    pcp052_odBoxOk 2
      ⟨1857, 1861, 512, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_2 :
    pcp052_odBoxOk 2
      ⟨1861, 1865, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_3 :
    pcp052_odBoxOk 2
      ⟨1865, 1873, 512, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_4 :
    pcp052_odBoxOk 2
      ⟨1873, 1881, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_5 :
    pcp052_odBoxOk 2
      ⟨1881, 1889, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_6 :
    pcp052_odBoxOk 2
      ⟨1889, 1897, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_7 :
    pcp052_odBoxOk 2
      ⟨1897, 1905, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_8 :
    pcp052_odBoxOk 2
      ⟨1905, 1913, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_9 :
    pcp052_odBoxOk 2
      ⟨1913, 1929, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_10 :
    pcp052_odBoxOk 2
      ⟨1929, 1945, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_11 :
    pcp052_odBoxOk 2
      ⟨1945, 1961, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_12 :
    pcp052_odBoxOk 2
      ⟨1961, 1977, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_13 :
    pcp052_odBoxOk 2
      ⟨1977, 1993, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_14 :
    pcp052_odBoxOk 2
      ⟨1993, 2009, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_15 :
    pcp052_odBoxOk 2
      ⟨2009, 2025, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_16 :
    pcp052_odBoxOk 2
      ⟨2025, 2041, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_17 :
    pcp052_odBoxOk 2
      ⟨2041, 2057, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_18 :
    pcp052_odBoxOk 2
      ⟨2057, 2073, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_19 :
    pcp052_odBoxOk 2
      ⟨2073, 2089, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_20 :
    pcp052_odBoxOk 2
      ⟨2089, 2105, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_21 :
    pcp052_odBoxOk 2
      ⟨2105, 2121, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_22 :
    pcp052_odBoxOk 2
      ⟨2121, 2137, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_23 :
    pcp052_odBoxOk 2
      ⟨2137, 2153, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_24 :
    pcp052_odBoxOk 2
      ⟨2153, 2169, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_25 :
    pcp052_odBoxOk 2
      ⟨2169, 2185, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_26 :
    pcp052_odBoxOk 2
      ⟨2185, 2201, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_27 :
    pcp052_odBoxOk 2
      ⟨2201, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_28 :
    pcp052_odBoxOk 2
      ⟨2217, 2225, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_29 :
    pcp052_odBoxOk 2
      ⟨2225, 2233, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_30 :
    pcp052_odBoxOk 2
      ⟨2233, 2241, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_31 :
    pcp052_odBoxOk 2
      ⟨2241, 2249, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_32 :
    pcp052_odBoxOk 2
      ⟨2249, 2253, 512, 44, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s1_33 :
    pcp052_odBoxOk 2
      ⟨2253, 2254, 512, 50, 17, 2, false⟩ = true := by
  decide +kernel
def pcp052_od2_s1_boxes : List OddFastBox :=
  [⟨1855, 1857, 512, 51, 19, 1, false⟩, ⟨1857, 1861, 512, 45, 16, 1, false⟩,
   ⟨1861, 1865, 512, 45, 15, 1, false⟩, ⟨1865, 1873, 512, 45, 16, 1, false⟩,
   ⟨1873, 1881, 512, 45, 14, 1, false⟩, ⟨1881, 1889, 512, 45, 13, 1, false⟩,
   ⟨1889, 1897, 512, 45, 13, 1, false⟩, ⟨1897, 1905, 512, 45, 13, 1, false⟩,
   ⟨1905, 1913, 512, 45, 13, 1, false⟩, ⟨1913, 1929, 512, 45, 15, 1, false⟩,
   ⟨1929, 1945, 512, 45, 13, 1, false⟩, ⟨1945, 1961, 512, 45, 13, 1, false⟩,
   ⟨1961, 1977, 512, 45, 13, 1, false⟩, ⟨1977, 1993, 512, 45, 12, 1, false⟩,
   ⟨1993, 2009, 512, 45, 12, 1, false⟩, ⟨2009, 2025, 512, 45, 12, 1, false⟩,
   ⟨2025, 2041, 512, 45, 12, 1, false⟩, ⟨2041, 2057, 512, 45, 12, 1, false⟩,
   ⟨2057, 2073, 512, 44, 12, 1, false⟩, ⟨2073, 2089, 512, 44, 12, 1, false⟩,
   ⟨2089, 2105, 512, 44, 12, 1, false⟩, ⟨2105, 2121, 512, 44, 12, 1, false⟩,
   ⟨2121, 2137, 512, 44, 12, 1, false⟩, ⟨2137, 2153, 512, 44, 12, 1, false⟩,
   ⟨2153, 2169, 512, 44, 13, 1, false⟩, ⟨2169, 2185, 512, 44, 13, 1, false⟩,
   ⟨2185, 2201, 512, 44, 13, 1, false⟩, ⟨2201, 2217, 512, 44, 15, 1, false⟩,
   ⟨2217, 2225, 512, 44, 13, 1, false⟩, ⟨2225, 2233, 512, 44, 13, 1, false⟩,
   ⟨2233, 2241, 512, 44, 14, 1, false⟩, ⟨2241, 2249, 512, 44, 17, 1, false⟩,
   ⟨2249, 2253, 512, 44, 19, 1, false⟩, ⟨2253, 2254, 512, 50, 17, 2, false⟩]
theorem pcp052_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 2 48 1 2254 512 1855 512 pcp052_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s1_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od2_s1 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 2
        1855 512 2254 512) :=
  pcp052_oddSeg 2 1855 512 (by decide) 2254 512 (by decide)
    pcp052_od2_s1_boxes rfl pcp052_od2_s1_ok

theorem pcp052_od2_s2_0 :
    pcp052_odBoxOk 2
      ⟨1219, 1220, 256, 50, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_1 :
    pcp052_odBoxOk 2
      ⟨610, 611, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_2 :
    pcp052_odBoxOk 2
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_3 :
    pcp052_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_4 :
    pcp052_odBoxOk 2
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_5 :
    pcp052_odBoxOk 2
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_6 :
    pcp052_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_7 :
    pcp052_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_8 :
    pcp052_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_9 :
    pcp052_odBoxOk 2
      ⟨635, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_10 :
    pcp052_odBoxOk 2
      ⟨643, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_11 :
    pcp052_odBoxOk 2
      ⟨651, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_12 :
    pcp052_odBoxOk 2
      ⟨659, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_13 :
    pcp052_odBoxOk 2
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_14 :
    pcp052_odBoxOk 2
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_15 :
    pcp052_odBoxOk 2
      ⟨683, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_16 :
    pcp052_odBoxOk 2
      ⟨691, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_17 :
    pcp052_odBoxOk 2
      ⟨707, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_18 :
    pcp052_odBoxOk 2
      ⟨723, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_19 :
    pcp052_odBoxOk 2
      ⟨739, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_20 :
    pcp052_odBoxOk 2
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_21 :
    pcp052_odBoxOk 2
      ⟨771, 787, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_22 :
    pcp052_odBoxOk 2
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_23 :
    pcp052_odBoxOk 2
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_24 :
    pcp052_odBoxOk 2
      ⟨819, 835, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_25 :
    pcp052_odBoxOk 2
      ⟨835, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_26 :
    pcp052_odBoxOk 2
      ⟨867, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_27 :
    pcp052_odBoxOk 2
      ⟨899, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_28 :
    pcp052_odBoxOk 2
      ⟨931, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_29 :
    pcp052_odBoxOk 2
      ⟨963, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_30 :
    pcp052_odBoxOk 2
      ⟨995, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_31 :
    pcp052_odBoxOk 2
      ⟨1027, 1059, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_32 :
    pcp052_odBoxOk 2
      ⟨1059, 1091, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_33 :
    pcp052_odBoxOk 2
      ⟨1091, 1123, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_34 :
    pcp052_odBoxOk 2
      ⟨1123, 1155, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_35 :
    pcp052_odBoxOk 2
      ⟨1155, 1187, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_36 :
    pcp052_odBoxOk 2
      ⟨1187, 1219, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_37 :
    pcp052_odBoxOk 2
      ⟨1219, 1251, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_38 :
    pcp052_odBoxOk 2
      ⟨1251, 1283, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_39 :
    pcp052_odBoxOk 2
      ⟨1283, 1347, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_40 :
    pcp052_odBoxOk 2
      ⟨1347, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_41 :
    pcp052_odBoxOk 2
      ⟨1411, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_42 :
    pcp052_odBoxOk 2
      ⟨1475, 1539, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_43 :
    pcp052_odBoxOk 2
      ⟨1539, 1603, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_44 :
    pcp052_odBoxOk 2
      ⟨1603, 1667, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_45 :
    pcp052_odBoxOk 2
      ⟨1667, 1731, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_46 :
    pcp052_odBoxOk 2
      ⟨1731, 1795, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_47 :
    pcp052_odBoxOk 2
      ⟨1795, 1859, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_48 :
    pcp052_odBoxOk 2
      ⟨1859, 1923, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_49 :
    pcp052_odBoxOk 2
      ⟨1923, 1987, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_50 :
    pcp052_odBoxOk 2
      ⟨1987, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_51 :
    pcp052_odBoxOk 2
      ⟨2051, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_52 :
    pcp052_odBoxOk 2
      ⟨2115, 2243, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_53 :
    pcp052_odBoxOk 2
      ⟨2243, 2371, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_54 :
    pcp052_odBoxOk 2
      ⟨2371, 2499, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_55 :
    pcp052_odBoxOk 2
      ⟨2499, 2627, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_56 :
    pcp052_odBoxOk 2
      ⟨2627, 2755, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_57 :
    pcp052_odBoxOk 2
      ⟨2755, 2883, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_58 :
    pcp052_odBoxOk 2
      ⟨2883, 3011, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_59 :
    pcp052_odBoxOk 2
      ⟨3011, 3139, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_60 :
    pcp052_odBoxOk 2
      ⟨3139, 3267, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_61 :
    pcp052_odBoxOk 2
      ⟨3267, 3395, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_62 :
    pcp052_odBoxOk 2
      ⟨3395, 3523, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_63 :
    pcp052_odBoxOk 2
      ⟨3523, 3779, 128, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_64 :
    pcp052_odBoxOk 2
      ⟨3779, 4035, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_65 :
    pcp052_odBoxOk 2
      ⟨4035, 4291, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_66 :
    pcp052_odBoxOk 2
      ⟨4291, 4547, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_67 :
    pcp052_odBoxOk 2
      ⟨4547, 4803, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_68 :
    pcp052_odBoxOk 2
      ⟨4803, 5059, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_69 :
    pcp052_odBoxOk 2
      ⟨5059, 5315, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_70 :
    pcp052_odBoxOk 2
      ⟨5315, 5571, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_71 :
    pcp052_odBoxOk 2
      ⟨5571, 5827, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od2_s2_72 :
    pcp052_odBoxOk 2
      ⟨5827, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp052_od2_s2_boxes : List OddFastBox :=
  [⟨1219, 1220, 256, 50, 15, 2, false⟩, ⟨610, 611, 128, 44, 15, 1, false⟩,
   ⟨611, 613, 128, 44, 14, 1, false⟩, ⟨613, 615, 128, 44, 13, 1, false⟩,
   ⟨615, 619, 128, 44, 13, 1, false⟩, ⟨619, 623, 128, 44, 12, 1, false⟩,
   ⟨623, 627, 128, 44, 11, 1, false⟩, ⟨627, 631, 128, 44, 11, 1, false⟩,
   ⟨631, 635, 128, 44, 11, 1, false⟩, ⟨635, 643, 128, 44, 12, 1, false⟩,
   ⟨643, 651, 128, 43, 11, 1, false⟩, ⟨651, 659, 128, 43, 11, 1, false⟩,
   ⟨659, 667, 128, 43, 10, 1, false⟩, ⟨667, 675, 128, 43, 9, 1, false⟩,
   ⟨675, 683, 128, 43, 9, 1, false⟩, ⟨683, 691, 128, 43, 9, 1, false⟩,
   ⟨691, 707, 128, 43, 11, 1, false⟩, ⟨707, 723, 128, 43, 10, 1, false⟩,
   ⟨723, 739, 128, 43, 9, 1, false⟩, ⟨739, 755, 128, 43, 9, 1, false⟩,
   ⟨755, 771, 128, 43, 8, 1, false⟩, ⟨771, 787, 128, 42, 8, 1, false⟩,
   ⟨787, 803, 128, 42, 7, 1, false⟩, ⟨803, 819, 128, 42, 7, 1, false⟩,
   ⟨819, 835, 128, 42, 7, 1, false⟩, ⟨835, 867, 128, 42, 10, 1, false⟩,
   ⟨867, 899, 128, 42, 8, 1, false⟩, ⟨899, 931, 128, 41, 8, 1, false⟩,
   ⟨931, 963, 128, 41, 7, 1, false⟩, ⟨963, 995, 128, 41, 7, 1, false⟩,
   ⟨995, 1027, 128, 41, 7, 1, false⟩, ⟨1027, 1059, 128, 40, 7, 1, false⟩,
   ⟨1059, 1091, 128, 40, 6, 1, false⟩, ⟨1091, 1123, 128, 40, 6, 1, false⟩,
   ⟨1123, 1155, 128, 40, 6, 1, false⟩, ⟨1155, 1187, 128, 39, 5, 1, false⟩,
   ⟨1187, 1219, 128, 39, 5, 1, false⟩, ⟨1219, 1251, 128, 39, 5, 1, false⟩,
   ⟨1251, 1283, 128, 39, 5, 1, false⟩, ⟨1283, 1347, 128, 38, 8, 1, false⟩,
   ⟨1347, 1411, 128, 38, 7, 1, false⟩, ⟨1411, 1475, 128, 37, 6, 1, false⟩,
   ⟨1475, 1539, 128, 37, 6, 1, false⟩, ⟨1539, 1603, 128, 36, 6, 1, false⟩,
   ⟨1603, 1667, 128, 36, 5, 1, false⟩, ⟨1667, 1731, 128, 35, 5, 1, false⟩,
   ⟨1731, 1795, 128, 35, 5, 1, false⟩, ⟨1795, 1859, 128, 34, 5, 1, false⟩,
   ⟨1859, 1923, 128, 34, 5, 1, false⟩, ⟨1923, 1987, 128, 33, 6, 0, false⟩,
   ⟨1987, 2051, 128, 33, 5, 0, false⟩, ⟨2051, 2115, 128, 32, 5, 0, false⟩,
   ⟨2115, 2243, 128, 32, 7, 1, false⟩, ⟨2243, 2371, 128, 31, 6, 1, false⟩,
   ⟨2371, 2499, 128, 30, 6, 0, false⟩, ⟨2499, 2627, 128, 29, 5, 0, false⟩,
   ⟨2627, 2755, 128, 28, 5, 0, false⟩, ⟨2755, 2883, 128, 27, 5, 0, false⟩,
   ⟨2883, 3011, 128, 26, 5, 0, false⟩, ⟨3011, 3139, 128, 25, 4, 0, false⟩,
   ⟨3139, 3267, 128, 24, 4, 0, false⟩, ⟨3267, 3395, 128, 23, 4, 0, false⟩,
   ⟨3395, 3523, 128, 22, 4, 0, false⟩, ⟨3523, 3779, 128, 21, 8, 0, false⟩,
   ⟨3779, 4035, 128, 19, 6, 0, false⟩, ⟨4035, 4291, 128, 17, 5, 0, false⟩,
   ⟨4291, 4547, 128, 15, 5, 0, false⟩, ⟨4547, 4803, 128, 13, 5, 0, false⟩,
   ⟨4803, 5059, 128, 11, 4, 0, false⟩, ⟨5059, 5315, 128, 9, 4, 0, false⟩,
   ⟨5315, 5571, 128, 7, 4, 0, false⟩, ⟨5571, 5827, 128, 5, 4, 0, false⟩,
   ⟨5827, 6144, 128, 3, 3, 0, false⟩]
theorem pcp052_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 2 48 1 6144 128 1219 256 pcp052_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od2_s2_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od2_s2 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 2
        1219 256 6144 128) :=
  pcp052_oddSeg 2 1219 256 (by decide) 6144 128 (by decide)
    pcp052_od2_s2_boxes rfl pcp052_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
