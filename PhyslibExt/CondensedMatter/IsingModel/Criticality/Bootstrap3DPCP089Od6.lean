/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 6 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od6_s0_0 :
    pcp089_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_1 :
    pcp089_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_2 :
    pcp089_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_3 :
    pcp089_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_4 :
    pcp089_odBoxOk 6
      ⟨230, 231, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_5 :
    pcp089_odBoxOk 6
      ⟨231, 232, 32, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_6 :
    pcp089_odBoxOk 6
      ⟨464, 465, 64, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_7 :
    pcp089_odBoxOk 6
      ⟨930, 931, 128, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od6_s0_8 :
    pcp089_odBoxOk 6
      ⟨1862, 1863, 256, 47, 16, 4, true⟩ = true := by
  decide +kernel
def pcp089_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 12, 1, true⟩, ⟨231, 232, 32, 41, 13, 4, true⟩,
   ⟨464, 465, 64, 41, 15, 1, true⟩, ⟨930, 931, 128, 41, 13, 4, true⟩,
   ⟨1862, 1863, 256, 47, 16, 4, true⟩]
theorem pcp089_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 6 48 1 1863 256 112 16 pcp089_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od6_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 6
        112 16 1863 256) :=
  pcp089_oddSeg 6 112 16 (by decide) 1863 256 (by decide)
    pcp089_od6_s0_boxes rfl pcp089_od6_s0_ok

theorem pcp089_od6_s1_0 :
    pcp089_odBoxOk 6
      ⟨1923, 1925, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_1 :
    pcp089_odBoxOk 6
      ⟨1925, 1929, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_2 :
    pcp089_odBoxOk 6
      ⟨1929, 1933, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_3 :
    pcp089_odBoxOk 6
      ⟨1933, 1941, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_4 :
    pcp089_odBoxOk 6
      ⟨1941, 1949, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_5 :
    pcp089_odBoxOk 6
      ⟨1949, 1957, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_6 :
    pcp089_odBoxOk 6
      ⟨1957, 1965, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_7 :
    pcp089_odBoxOk 6
      ⟨1965, 1981, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_8 :
    pcp089_odBoxOk 6
      ⟨1981, 1997, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_9 :
    pcp089_odBoxOk 6
      ⟨1997, 2013, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_10 :
    pcp089_odBoxOk 6
      ⟨2013, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_11 :
    pcp089_odBoxOk 6
      ⟨2029, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_12 :
    pcp089_odBoxOk 6
      ⟨2045, 2061, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_13 :
    pcp089_odBoxOk 6
      ⟨2061, 2093, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_14 :
    pcp089_odBoxOk 6
      ⟨2093, 2125, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_15 :
    pcp089_odBoxOk 6
      ⟨2125, 2157, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_16 :
    pcp089_odBoxOk 6
      ⟨2157, 2189, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_17 :
    pcp089_odBoxOk 6
      ⟨2189, 2221, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_18 :
    pcp089_odBoxOk 6
      ⟨2221, 2253, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_19 :
    pcp089_odBoxOk 6
      ⟨2253, 2285, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_20 :
    pcp089_odBoxOk 6
      ⟨2285, 2317, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_21 :
    pcp089_odBoxOk 6
      ⟨2317, 2381, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_22 :
    pcp089_odBoxOk 6
      ⟨2381, 2445, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_23 :
    pcp089_odBoxOk 6
      ⟨2445, 2509, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_24 :
    pcp089_odBoxOk 6
      ⟨2509, 2573, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_25 :
    pcp089_odBoxOk 6
      ⟨2573, 2637, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_26 :
    pcp089_odBoxOk 6
      ⟨2637, 2701, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_27 :
    pcp089_odBoxOk 6
      ⟨2701, 2765, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_28 :
    pcp089_odBoxOk 6
      ⟨2765, 2829, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_29 :
    pcp089_odBoxOk 6
      ⟨2829, 2957, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_30 :
    pcp089_odBoxOk 6
      ⟨2957, 3085, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_31 :
    pcp089_odBoxOk 6
      ⟨3085, 3213, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_32 :
    pcp089_odBoxOk 6
      ⟨3213, 3341, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_33 :
    pcp089_odBoxOk 6
      ⟨3341, 3469, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_34 :
    pcp089_odBoxOk 6
      ⟨3469, 3597, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_35 :
    pcp089_odBoxOk 6
      ⟨3597, 3725, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_36 :
    pcp089_odBoxOk 6
      ⟨3725, 3981, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_37 :
    pcp089_odBoxOk 6
      ⟨3981, 4237, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_38 :
    pcp089_odBoxOk 6
      ⟨4237, 4493, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_39 :
    pcp089_odBoxOk 6
      ⟨4493, 4749, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_40 :
    pcp089_odBoxOk 6
      ⟨4749, 5005, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_41 :
    pcp089_odBoxOk 6
      ⟨5005, 5261, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_42 :
    pcp089_odBoxOk 6
      ⟨5261, 5517, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_43 :
    pcp089_odBoxOk 6
      ⟨5517, 6029, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_44 :
    pcp089_odBoxOk 6
      ⟨6029, 6541, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_45 :
    pcp089_odBoxOk 6
      ⟨6541, 7053, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_46 :
    pcp089_odBoxOk 6
      ⟨7053, 7565, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_47 :
    pcp089_odBoxOk 6
      ⟨7565, 8077, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_48 :
    pcp089_odBoxOk 6
      ⟨8077, 8589, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_49 :
    pcp089_odBoxOk 6
      ⟨8589, 9101, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_50 :
    pcp089_odBoxOk 6
      ⟨9101, 10125, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_51 :
    pcp089_odBoxOk 6
      ⟨10125, 11149, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_52 :
    pcp089_odBoxOk 6
      ⟨11149, 12173, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od6_s1_53 :
    pcp089_odBoxOk 6
      ⟨12173, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp089_od6_s1_boxes : List OddFastBox :=
  [⟨1923, 1925, 256, 41, 14, 1, false⟩, ⟨1925, 1929, 256, 41, 13, 1, false⟩,
   ⟨1929, 1933, 256, 41, 12, 1, false⟩, ⟨1933, 1941, 256, 41, 14, 1, false⟩,
   ⟨1941, 1949, 256, 41, 11, 1, false⟩, ⟨1949, 1957, 256, 41, 11, 1, false⟩,
   ⟨1957, 1965, 256, 41, 10, 1, false⟩, ⟨1965, 1981, 256, 41, 15, 1, false⟩,
   ⟨1981, 1997, 256, 41, 11, 1, false⟩, ⟨1997, 2013, 256, 41, 10, 1, false⟩,
   ⟨2013, 2029, 256, 41, 9, 1, false⟩, ⟨2029, 2045, 256, 41, 9, 1, false⟩,
   ⟨2045, 2061, 256, 41, 9, 1, false⟩, ⟨2061, 2093, 256, 40, 11, 1, false⟩,
   ⟨2093, 2125, 256, 40, 9, 1, false⟩, ⟨2125, 2157, 256, 40, 9, 1, false⟩,
   ⟨2157, 2189, 256, 40, 8, 1, false⟩, ⟨2189, 2221, 256, 40, 8, 1, false⟩,
   ⟨2221, 2253, 256, 40, 7, 1, false⟩, ⟨2253, 2285, 256, 40, 7, 1, false⟩,
   ⟨2285, 2317, 256, 40, 7, 1, false⟩, ⟨2317, 2381, 256, 39, 9, 1, false⟩,
   ⟨2381, 2445, 256, 39, 8, 1, false⟩, ⟨2445, 2509, 256, 39, 7, 1, false⟩,
   ⟨2509, 2573, 256, 39, 7, 1, false⟩, ⟨2573, 2637, 256, 38, 7, 1, false⟩,
   ⟨2637, 2701, 256, 38, 6, 1, false⟩, ⟨2701, 2765, 256, 38, 6, 1, false⟩,
   ⟨2765, 2829, 256, 38, 6, 1, false⟩, ⟨2829, 2957, 256, 37, 8, 1, false⟩,
   ⟨2957, 3085, 256, 37, 7, 1, false⟩, ⟨3085, 3213, 256, 36, 6, 1, false⟩,
   ⟨3213, 3341, 256, 36, 6, 1, false⟩, ⟨3341, 3469, 256, 35, 6, 1, false⟩,
   ⟨3469, 3597, 256, 35, 5, 1, false⟩, ⟨3597, 3725, 256, 34, 5, 1, false⟩,
   ⟨3725, 3981, 256, 34, 7, 1, false⟩, ⟨3981, 4237, 256, 33, 6, 1, false⟩,
   ⟨4237, 4493, 256, 32, 6, 1, false⟩, ⟨4493, 4749, 256, 31, 5, 1, false⟩,
   ⟨4749, 5005, 256, 30, 6, 0, false⟩, ⟨5005, 5261, 256, 29, 6, 0, false⟩,
   ⟨5261, 5517, 256, 28, 5, 0, false⟩, ⟨5517, 6029, 256, 27, 7, 1, false⟩,
   ⟨6029, 6541, 256, 25, 6, 0, false⟩, ⟨6541, 7053, 256, 23, 6, 0, false⟩,
   ⟨7053, 7565, 256, 21, 5, 0, false⟩, ⟨7565, 8077, 256, 19, 5, 0, false⟩,
   ⟨8077, 8589, 256, 17, 5, 0, false⟩, ⟨8589, 9101, 256, 15, 4, 0, false⟩,
   ⟨9101, 10125, 256, 13, 7, 0, false⟩, ⟨10125, 11149, 256, 9, 6, 0, false⟩,
   ⟨11149, 12173, 256, 5, 4, 0, false⟩, ⟨12173, 12288, 256, 1, 1, 0, false⟩]
theorem pcp089_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 6 48 1 12288 256 1923 256 pcp089_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od6_s1_53 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od6_s1 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 6
        1923 256 12288 256) :=
  pcp089_oddSeg 6 1923 256 (by decide) 12288 256 (by decide)
    pcp089_od6_s1_boxes rfl pcp089_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
