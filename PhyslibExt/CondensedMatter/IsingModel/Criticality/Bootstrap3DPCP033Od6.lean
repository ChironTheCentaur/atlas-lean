/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP033Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp033_od6_s0_0 :
    pcp033_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_1 :
    pcp033_odBoxOk 6
      ⟨226, 227, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_2 :
    pcp033_odBoxOk 6
      ⟨227, 228, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_3 :
    pcp033_odBoxOk 6
      ⟨228, 229, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_4 :
    pcp033_odBoxOk 6
      ⟨229, 230, 32, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_5 :
    pcp033_odBoxOk 6
      ⟨460, 461, 64, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_6 :
    pcp033_odBoxOk 6
      ⟨922, 923, 128, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s0_7 :
    pcp033_odBoxOk 6
      ⟨1846, 1847, 256, 47, 16, 5, true⟩ = true := by
  decide +kernel
def pcp033_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨226, 227, 32, 41, 10, 1, true⟩,
   ⟨227, 228, 32, 41, 11, 1, true⟩, ⟨228, 229, 32, 41, 12, 1, true⟩,
   ⟨229, 230, 32, 41, 15, 1, true⟩, ⟨460, 461, 64, 41, 15, 1, true⟩,
   ⟨922, 923, 128, 41, 13, 4, true⟩, ⟨1846, 1847, 256, 47, 16, 5, true⟩]
theorem pcp033_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 6 48 1 1847 256 112 16 pcp033_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od6_s0 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 6
        112 16 1847 256) :=
  pcp033_oddSeg 6 112 16 (by decide) 1847 256 (by decide)
    pcp033_od6_s0_boxes rfl pcp033_od6_s0_ok

theorem pcp033_od6_s1_0 :
    pcp033_odBoxOk 6
      ⟨1903, 1905, 256, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_1 :
    pcp033_odBoxOk 6
      ⟨1905, 1909, 256, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_2 :
    pcp033_odBoxOk 6
      ⟨1909, 1917, 256, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_3 :
    pcp033_odBoxOk 6
      ⟨1917, 1925, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_4 :
    pcp033_odBoxOk 6
      ⟨1925, 1933, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_5 :
    pcp033_odBoxOk 6
      ⟨1933, 1941, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_6 :
    pcp033_odBoxOk 6
      ⟨1941, 1949, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_7 :
    pcp033_odBoxOk 6
      ⟨1949, 1965, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_8 :
    pcp033_odBoxOk 6
      ⟨1965, 1981, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_9 :
    pcp033_odBoxOk 6
      ⟨1981, 1997, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_10 :
    pcp033_odBoxOk 6
      ⟨1997, 2013, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_11 :
    pcp033_odBoxOk 6
      ⟨2013, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_12 :
    pcp033_odBoxOk 6
      ⟨2029, 2045, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_13 :
    pcp033_odBoxOk 6
      ⟨2045, 2077, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_14 :
    pcp033_odBoxOk 6
      ⟨2077, 2109, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_15 :
    pcp033_odBoxOk 6
      ⟨2109, 2141, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_16 :
    pcp033_odBoxOk 6
      ⟨2141, 2173, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_17 :
    pcp033_odBoxOk 6
      ⟨2173, 2205, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_18 :
    pcp033_odBoxOk 6
      ⟨2205, 2237, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_19 :
    pcp033_odBoxOk 6
      ⟨2237, 2269, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_20 :
    pcp033_odBoxOk 6
      ⟨2269, 2333, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_21 :
    pcp033_odBoxOk 6
      ⟨2333, 2397, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_22 :
    pcp033_odBoxOk 6
      ⟨2397, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_23 :
    pcp033_odBoxOk 6
      ⟨2461, 2525, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_24 :
    pcp033_odBoxOk 6
      ⟨2525, 2589, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_25 :
    pcp033_odBoxOk 6
      ⟨2589, 2653, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_26 :
    pcp033_odBoxOk 6
      ⟨2653, 2717, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_27 :
    pcp033_odBoxOk 6
      ⟨2717, 2781, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_28 :
    pcp033_odBoxOk 6
      ⟨2781, 2909, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_29 :
    pcp033_odBoxOk 6
      ⟨2909, 3037, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_30 :
    pcp033_odBoxOk 6
      ⟨3037, 3165, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_31 :
    pcp033_odBoxOk 6
      ⟨3165, 3293, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_32 :
    pcp033_odBoxOk 6
      ⟨3293, 3421, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_33 :
    pcp033_odBoxOk 6
      ⟨3421, 3549, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_34 :
    pcp033_odBoxOk 6
      ⟨3549, 3677, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_35 :
    pcp033_odBoxOk 6
      ⟨3677, 3933, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_36 :
    pcp033_odBoxOk 6
      ⟨3933, 4189, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_37 :
    pcp033_odBoxOk 6
      ⟨4189, 4445, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_38 :
    pcp033_odBoxOk 6
      ⟨4445, 4701, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_39 :
    pcp033_odBoxOk 6
      ⟨4701, 4957, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_40 :
    pcp033_odBoxOk 6
      ⟨4957, 5213, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_41 :
    pcp033_odBoxOk 6
      ⟨5213, 5469, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_42 :
    pcp033_odBoxOk 6
      ⟨5469, 5981, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_43 :
    pcp033_odBoxOk 6
      ⟨5981, 6493, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_44 :
    pcp033_odBoxOk 6
      ⟨6493, 7005, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_45 :
    pcp033_odBoxOk 6
      ⟨7005, 7517, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_46 :
    pcp033_odBoxOk 6
      ⟨7517, 8029, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_47 :
    pcp033_odBoxOk 6
      ⟨8029, 8541, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_48 :
    pcp033_odBoxOk 6
      ⟨8541, 9053, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_49 :
    pcp033_odBoxOk 6
      ⟨9053, 10077, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_50 :
    pcp033_odBoxOk 6
      ⟨10077, 11101, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_51 :
    pcp033_odBoxOk 6
      ⟨11101, 12125, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp033_od6_s1_52 :
    pcp033_odBoxOk 6
      ⟨12125, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp033_od6_s1_boxes : List OddFastBox :=
  [⟨1903, 1905, 256, 41, 13, 4, true⟩, ⟨1905, 1909, 256, 41, 14, 1, true⟩,
   ⟨1909, 1917, 256, 41, 13, 4, true⟩, ⟨1917, 1925, 256, 41, 11, 1, true⟩,
   ⟨1925, 1933, 256, 41, 11, 1, false⟩, ⟨1933, 1941, 256, 41, 10, 1, false⟩,
   ⟨1941, 1949, 256, 41, 10, 1, false⟩, ⟨1949, 1965, 256, 41, 12, 1, false⟩,
   ⟨1965, 1981, 256, 41, 10, 1, false⟩, ⟨1981, 1997, 256, 41, 9, 1, false⟩,
   ⟨1997, 2013, 256, 41, 9, 1, false⟩, ⟨2013, 2029, 256, 41, 9, 1, false⟩,
   ⟨2029, 2045, 256, 41, 8, 1, false⟩, ⟨2045, 2077, 256, 41, 10, 1, false⟩,
   ⟨2077, 2109, 256, 40, 9, 1, false⟩, ⟨2109, 2141, 256, 40, 8, 1, false⟩,
   ⟨2141, 2173, 256, 40, 8, 1, false⟩, ⟨2173, 2205, 256, 40, 8, 1, false⟩,
   ⟨2205, 2237, 256, 40, 7, 1, false⟩, ⟨2237, 2269, 256, 40, 7, 1, false⟩,
   ⟨2269, 2333, 256, 40, 10, 1, false⟩, ⟨2333, 2397, 256, 39, 8, 1, false⟩,
   ⟨2397, 2461, 256, 39, 7, 1, false⟩, ⟨2461, 2525, 256, 39, 7, 1, false⟩,
   ⟨2525, 2589, 256, 39, 7, 1, false⟩, ⟨2589, 2653, 256, 38, 6, 1, false⟩,
   ⟨2653, 2717, 256, 38, 6, 1, false⟩, ⟨2717, 2781, 256, 38, 6, 1, false⟩,
   ⟨2781, 2909, 256, 38, 8, 1, false⟩, ⟨2909, 3037, 256, 37, 7, 1, false⟩,
   ⟨3037, 3165, 256, 37, 6, 1, false⟩, ⟨3165, 3293, 256, 36, 6, 1, false⟩,
   ⟨3293, 3421, 256, 36, 6, 1, false⟩, ⟨3421, 3549, 256, 35, 5, 1, false⟩,
   ⟨3549, 3677, 256, 35, 5, 1, false⟩, ⟨3677, 3933, 256, 34, 8, 1, false⟩,
   ⟨3933, 4189, 256, 33, 6, 1, false⟩, ⟨4189, 4445, 256, 32, 6, 1, false⟩,
   ⟨4445, 4701, 256, 31, 5, 1, false⟩, ⟨4701, 4957, 256, 30, 7, 0, false⟩,
   ⟨4957, 5213, 256, 29, 6, 0, false⟩, ⟨5213, 5469, 256, 28, 5, 0, false⟩,
   ⟨5469, 5981, 256, 27, 7, 1, false⟩, ⟨5981, 6493, 256, 25, 6, 0, false⟩,
   ⟨6493, 7005, 256, 23, 6, 0, false⟩, ⟨7005, 7517, 256, 21, 5, 0, false⟩,
   ⟨7517, 8029, 256, 19, 5, 0, false⟩, ⟨8029, 8541, 256, 17, 5, 0, false⟩,
   ⟨8541, 9053, 256, 15, 4, 0, false⟩, ⟨9053, 10077, 256, 13, 7, 0, false⟩,
   ⟨10077, 11101, 256, 9, 6, 0, false⟩, ⟨11101, 12125, 256, 5, 4, 0, false⟩,
   ⟨12125, 12288, 256, 1, 1, 0, false⟩]
theorem pcp033_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp033_pPos pcp033_pNeg pcp033_pPosCol pcp033_pNegCol
      515 517 1210 1220 1000 6 48 1 12288 256 1903 256 pcp033_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp033_od6_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp033_od6_s1 :
    OnRect 515 517 1210 1220 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp033_alpha 48 1 6
        1903 256 12288 256) :=
  pcp033_oddSeg 6 1903 256 (by decide) 12288 256 (by decide)
    pcp033_od6_s1_boxes rfl pcp033_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
