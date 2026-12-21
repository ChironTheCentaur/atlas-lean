/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP057Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp057_od6_s0_0 :
    pcp057_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_1 :
    pcp057_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_2 :
    pcp057_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_3 :
    pcp057_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_4 :
    pcp057_odBoxOk 6
      ⟨230, 231, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_5 :
    pcp057_odBoxOk 6
      ⟨462, 463, 64, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_6 :
    pcp057_odBoxOk 6
      ⟨926, 927, 128, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp057_od6_s0_7 :
    pcp057_odBoxOk 6
      ⟨1854, 1855, 256, 47, 17, 4, true⟩ = true := by
  decide +kernel
def pcp057_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 13, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 14, 1, true⟩, ⟨462, 463, 64, 41, 14, 1, true⟩,
   ⟨926, 927, 128, 41, 13, 4, true⟩, ⟨1854, 1855, 256, 47, 17, 4, true⟩]
theorem pcp057_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 6 48 1 1855 256 112 16 pcp057_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od6_s0 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 6
        112 16 1855 256) :=
  pcp057_oddSeg 6 112 16 (by decide) 1855 256 (by decide)
    pcp057_od6_s0_boxes rfl pcp057_od6_s0_ok

theorem pcp057_od6_s1_0 :
    pcp057_odBoxOk 6
      ⟨1923, 1925, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_1 :
    pcp057_odBoxOk 6
      ⟨1925, 1929, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_2 :
    pcp057_odBoxOk 6
      ⟨1929, 1933, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_3 :
    pcp057_odBoxOk 6
      ⟨1933, 1941, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_4 :
    pcp057_odBoxOk 6
      ⟨1941, 1949, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_5 :
    pcp057_odBoxOk 6
      ⟨1949, 1957, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_6 :
    pcp057_odBoxOk 6
      ⟨1957, 1965, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_7 :
    pcp057_odBoxOk 6
      ⟨1965, 1981, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_8 :
    pcp057_odBoxOk 6
      ⟨1981, 1997, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_9 :
    pcp057_odBoxOk 6
      ⟨1997, 2013, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_10 :
    pcp057_odBoxOk 6
      ⟨2013, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_11 :
    pcp057_odBoxOk 6
      ⟨2029, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_12 :
    pcp057_odBoxOk 6
      ⟨2045, 2061, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_13 :
    pcp057_odBoxOk 6
      ⟨2061, 2093, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_14 :
    pcp057_odBoxOk 6
      ⟨2093, 2125, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_15 :
    pcp057_odBoxOk 6
      ⟨2125, 2157, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_16 :
    pcp057_odBoxOk 6
      ⟨2157, 2189, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_17 :
    pcp057_odBoxOk 6
      ⟨2189, 2221, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_18 :
    pcp057_odBoxOk 6
      ⟨2221, 2253, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_19 :
    pcp057_odBoxOk 6
      ⟨2253, 2285, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_20 :
    pcp057_odBoxOk 6
      ⟨2285, 2349, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_21 :
    pcp057_odBoxOk 6
      ⟨2349, 2413, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_22 :
    pcp057_odBoxOk 6
      ⟨2413, 2477, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_23 :
    pcp057_odBoxOk 6
      ⟨2477, 2541, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_24 :
    pcp057_odBoxOk 6
      ⟨2541, 2605, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_25 :
    pcp057_odBoxOk 6
      ⟨2605, 2669, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_26 :
    pcp057_odBoxOk 6
      ⟨2669, 2733, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_27 :
    pcp057_odBoxOk 6
      ⟨2733, 2797, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_28 :
    pcp057_odBoxOk 6
      ⟨2797, 2925, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_29 :
    pcp057_odBoxOk 6
      ⟨2925, 3053, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_30 :
    pcp057_odBoxOk 6
      ⟨3053, 3181, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_31 :
    pcp057_odBoxOk 6
      ⟨3181, 3309, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_32 :
    pcp057_odBoxOk 6
      ⟨3309, 3437, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_33 :
    pcp057_odBoxOk 6
      ⟨3437, 3565, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_34 :
    pcp057_odBoxOk 6
      ⟨3565, 3693, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_35 :
    pcp057_odBoxOk 6
      ⟨3693, 3949, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_36 :
    pcp057_odBoxOk 6
      ⟨3949, 4205, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_37 :
    pcp057_odBoxOk 6
      ⟨4205, 4461, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_38 :
    pcp057_odBoxOk 6
      ⟨4461, 4717, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_39 :
    pcp057_odBoxOk 6
      ⟨4717, 4973, 256, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_40 :
    pcp057_odBoxOk 6
      ⟨4973, 5229, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_41 :
    pcp057_odBoxOk 6
      ⟨5229, 5485, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_42 :
    pcp057_odBoxOk 6
      ⟨5485, 5997, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_43 :
    pcp057_odBoxOk 6
      ⟨5997, 6509, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_44 :
    pcp057_odBoxOk 6
      ⟨6509, 7021, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_45 :
    pcp057_odBoxOk 6
      ⟨7021, 7533, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_46 :
    pcp057_odBoxOk 6
      ⟨7533, 8045, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_47 :
    pcp057_odBoxOk 6
      ⟨8045, 8557, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_48 :
    pcp057_odBoxOk 6
      ⟨8557, 9069, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_49 :
    pcp057_odBoxOk 6
      ⟨9069, 10093, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_50 :
    pcp057_odBoxOk 6
      ⟨10093, 11117, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_51 :
    pcp057_odBoxOk 6
      ⟨11117, 12141, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od6_s1_52 :
    pcp057_odBoxOk 6
      ⟨12141, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp057_od6_s1_boxes : List OddFastBox :=
  [⟨1923, 1925, 256, 41, 13, 1, false⟩, ⟨1925, 1929, 256, 41, 13, 1, false⟩,
   ⟨1929, 1933, 256, 41, 12, 1, false⟩, ⟨1933, 1941, 256, 41, 13, 1, false⟩,
   ⟨1941, 1949, 256, 41, 11, 1, false⟩, ⟨1949, 1957, 256, 41, 11, 1, false⟩,
   ⟨1957, 1965, 256, 41, 10, 1, false⟩, ⟨1965, 1981, 256, 41, 12, 1, false⟩,
   ⟨1981, 1997, 256, 41, 10, 1, false⟩, ⟨1997, 2013, 256, 41, 9, 1, false⟩,
   ⟨2013, 2029, 256, 41, 9, 1, false⟩, ⟨2029, 2045, 256, 41, 9, 1, false⟩,
   ⟨2045, 2061, 256, 41, 9, 1, false⟩, ⟨2061, 2093, 256, 40, 11, 1, false⟩,
   ⟨2093, 2125, 256, 40, 9, 1, false⟩, ⟨2125, 2157, 256, 40, 8, 1, false⟩,
   ⟨2157, 2189, 256, 40, 8, 1, false⟩, ⟨2189, 2221, 256, 40, 8, 1, false⟩,
   ⟨2221, 2253, 256, 40, 7, 1, false⟩, ⟨2253, 2285, 256, 40, 7, 1, false⟩,
   ⟨2285, 2349, 256, 40, 10, 1, false⟩, ⟨2349, 2413, 256, 39, 8, 1, false⟩,
   ⟨2413, 2477, 256, 39, 7, 1, false⟩, ⟨2477, 2541, 256, 39, 7, 1, false⟩,
   ⟨2541, 2605, 256, 39, 7, 1, false⟩, ⟨2605, 2669, 256, 38, 6, 1, false⟩,
   ⟨2669, 2733, 256, 38, 6, 1, false⟩, ⟨2733, 2797, 256, 38, 6, 1, false⟩,
   ⟨2797, 2925, 256, 38, 8, 1, false⟩, ⟨2925, 3053, 256, 37, 7, 1, false⟩,
   ⟨3053, 3181, 256, 37, 6, 1, false⟩, ⟨3181, 3309, 256, 36, 6, 1, false⟩,
   ⟨3309, 3437, 256, 36, 6, 1, false⟩, ⟨3437, 3565, 256, 35, 5, 1, false⟩,
   ⟨3565, 3693, 256, 35, 5, 1, false⟩, ⟨3693, 3949, 256, 34, 8, 1, false⟩,
   ⟨3949, 4205, 256, 33, 6, 1, false⟩, ⟨4205, 4461, 256, 32, 6, 1, false⟩,
   ⟨4461, 4717, 256, 31, 5, 1, false⟩, ⟨4717, 4973, 256, 30, 8, 0, false⟩,
   ⟨4973, 5229, 256, 29, 6, 0, false⟩, ⟨5229, 5485, 256, 28, 5, 0, false⟩,
   ⟨5485, 5997, 256, 27, 7, 1, false⟩, ⟨5997, 6509, 256, 25, 6, 0, false⟩,
   ⟨6509, 7021, 256, 23, 6, 0, false⟩, ⟨7021, 7533, 256, 21, 5, 0, false⟩,
   ⟨7533, 8045, 256, 19, 5, 0, false⟩, ⟨8045, 8557, 256, 17, 5, 0, false⟩,
   ⟨8557, 9069, 256, 15, 4, 0, false⟩, ⟨9069, 10093, 256, 13, 7, 0, false⟩,
   ⟨10093, 11117, 256, 9, 6, 0, false⟩, ⟨11117, 12141, 256, 5, 4, 0, false⟩,
   ⟨12141, 12288, 256, 1, 1, 0, false⟩]
theorem pcp057_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 6 48 1 12288 256 1923 256 pcp057_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od6_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od6_s1 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 6
        1923 256 12288 256) :=
  pcp057_oddSeg 6 1923 256 (by decide) 12288 256 (by decide)
    pcp057_od6_s1_boxes rfl pcp057_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
