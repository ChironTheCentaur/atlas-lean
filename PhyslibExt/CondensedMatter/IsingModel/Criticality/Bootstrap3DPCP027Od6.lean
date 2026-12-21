/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od6_s0_0 :
    pcp027_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_1 :
    pcp027_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_2 :
    pcp027_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_3 :
    pcp027_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_4 :
    pcp027_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_5 :
    pcp027_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_6 :
    pcp027_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_7 :
    pcp027_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_8 :
    pcp027_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_9 :
    pcp027_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_10 :
    pcp027_odBoxOk 6
      ⟨238, 239, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_11 :
    pcp027_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_12 :
    pcp027_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_13 :
    pcp027_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_14 :
    pcp027_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_15 :
    pcp027_odBoxOk 6
      ⟨482, 483, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_16 :
    pcp027_odBoxOk 6
      ⟨966, 967, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_17 :
    pcp027_odBoxOk 6
      ⟨967, 968, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_18 :
    pcp027_odBoxOk 6
      ⟨968, 969, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_19 :
    pcp027_odBoxOk 6
      ⟨969, 970, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_20 :
    pcp027_odBoxOk 6
      ⟨1940, 1941, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_21 :
    pcp027_odBoxOk 6
      ⟨3882, 3883, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s0_22 :
    pcp027_odBoxOk 6
      ⟨3883, 3884, 512, 47, 16, 2, false⟩ = true := by
  decide +kernel
def pcp027_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 10, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 10, 1, true⟩, ⟨235, 236, 32, 41, 10, 1, true⟩,
   ⟨236, 237, 32, 41, 11, 1, true⟩, ⟨237, 238, 32, 41, 11, 1, true⟩,
   ⟨238, 239, 32, 41, 12, 1, true⟩, ⟨478, 479, 64, 41, 11, 1, true⟩,
   ⟨479, 480, 64, 41, 11, 1, true⟩, ⟨480, 481, 64, 41, 12, 1, false⟩,
   ⟨481, 482, 64, 41, 12, 1, false⟩, ⟨482, 483, 64, 41, 13, 1, false⟩,
   ⟨966, 967, 128, 41, 12, 1, false⟩, ⟨967, 968, 128, 41, 12, 1, false⟩,
   ⟨968, 969, 128, 41, 13, 1, false⟩, ⟨969, 970, 128, 41, 14, 1, false⟩,
   ⟨1940, 1941, 256, 47, 14, 1, false⟩, ⟨3882, 3883, 512, 47, 15, 1, false⟩,
   ⟨3883, 3884, 512, 47, 16, 2, false⟩]
theorem pcp027_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 3884 512 112 16 pcp027_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od6_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 6
        112 16 3884 512) :=
  pcp027_oddSeg 6 112 16 (by decide) 3884 512 (by decide)
    pcp027_od6_s0_boxes rfl pcp027_od6_s0_ok

theorem pcp027_od6_s1_0 :
    pcp027_odBoxOk 6
      ⟨2026, 2027, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_1 :
    pcp027_odBoxOk 6
      ⟨2027, 2029, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_2 :
    pcp027_odBoxOk 6
      ⟨2029, 2031, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_3 :
    pcp027_odBoxOk 6
      ⟨2031, 2033, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_4 :
    pcp027_odBoxOk 6
      ⟨2033, 2037, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_5 :
    pcp027_odBoxOk 6
      ⟨2037, 2041, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_6 :
    pcp027_odBoxOk 6
      ⟨2041, 2045, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_7 :
    pcp027_odBoxOk 6
      ⟨2045, 2049, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_8 :
    pcp027_odBoxOk 6
      ⟨2049, 2053, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_9 :
    pcp027_odBoxOk 6
      ⟨2053, 2057, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_10 :
    pcp027_odBoxOk 6
      ⟨2057, 2061, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_11 :
    pcp027_odBoxOk 6
      ⟨2061, 2065, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_12 :
    pcp027_odBoxOk 6
      ⟨2065, 2069, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_13 :
    pcp027_odBoxOk 6
      ⟨2069, 2073, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_14 :
    pcp027_odBoxOk 6
      ⟨2073, 2077, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_15 :
    pcp027_odBoxOk 6
      ⟨2077, 2081, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_16 :
    pcp027_odBoxOk 6
      ⟨2081, 2085, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_17 :
    pcp027_odBoxOk 6
      ⟨2085, 2093, 256, 40, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_18 :
    pcp027_odBoxOk 6
      ⟨2093, 2101, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_19 :
    pcp027_odBoxOk 6
      ⟨2101, 2109, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_20 :
    pcp027_odBoxOk 6
      ⟨2109, 2117, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_21 :
    pcp027_odBoxOk 6
      ⟨2117, 2125, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_22 :
    pcp027_odBoxOk 6
      ⟨2125, 2133, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_23 :
    pcp027_odBoxOk 6
      ⟨2133, 2141, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_24 :
    pcp027_odBoxOk 6
      ⟨2141, 2149, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_25 :
    pcp027_odBoxOk 6
      ⟨2149, 2157, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_26 :
    pcp027_odBoxOk 6
      ⟨2157, 2165, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_27 :
    pcp027_odBoxOk 6
      ⟨2165, 2173, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_28 :
    pcp027_odBoxOk 6
      ⟨2173, 2181, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_29 :
    pcp027_odBoxOk 6
      ⟨2181, 2189, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_30 :
    pcp027_odBoxOk 6
      ⟨2189, 2197, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_31 :
    pcp027_odBoxOk 6
      ⟨2197, 2205, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_32 :
    pcp027_odBoxOk 6
      ⟨2205, 2213, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_33 :
    pcp027_odBoxOk 6
      ⟨2213, 2221, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_34 :
    pcp027_odBoxOk 6
      ⟨2221, 2229, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_35 :
    pcp027_odBoxOk 6
      ⟨2229, 2237, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_36 :
    pcp027_odBoxOk 6
      ⟨2237, 2245, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_37 :
    pcp027_odBoxOk 6
      ⟨2245, 2253, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_38 :
    pcp027_odBoxOk 6
      ⟨2253, 2261, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_39 :
    pcp027_odBoxOk 6
      ⟨2261, 2269, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_40 :
    pcp027_odBoxOk 6
      ⟨2269, 2277, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_41 :
    pcp027_odBoxOk 6
      ⟨2277, 2285, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_42 :
    pcp027_odBoxOk 6
      ⟨2285, 2293, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_43 :
    pcp027_odBoxOk 6
      ⟨2293, 2301, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_44 :
    pcp027_odBoxOk 6
      ⟨2301, 2309, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_45 :
    pcp027_odBoxOk 6
      ⟨2309, 2317, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_46 :
    pcp027_odBoxOk 6
      ⟨2317, 2325, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_47 :
    pcp027_odBoxOk 6
      ⟨2325, 2333, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_48 :
    pcp027_odBoxOk 6
      ⟨2333, 2341, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_49 :
    pcp027_odBoxOk 6
      ⟨2341, 2349, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_50 :
    pcp027_odBoxOk 6
      ⟨2349, 2357, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_51 :
    pcp027_odBoxOk 6
      ⟨2357, 2365, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_52 :
    pcp027_odBoxOk 6
      ⟨2365, 2373, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_53 :
    pcp027_odBoxOk 6
      ⟨2373, 2381, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_54 :
    pcp027_odBoxOk 6
      ⟨2381, 2389, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_55 :
    pcp027_odBoxOk 6
      ⟨2389, 2397, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_56 :
    pcp027_odBoxOk 6
      ⟨2397, 2405, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_57 :
    pcp027_odBoxOk 6
      ⟨2405, 2413, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_58 :
    pcp027_odBoxOk 6
      ⟨2413, 2421, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_59 :
    pcp027_odBoxOk 6
      ⟨2421, 2429, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_60 :
    pcp027_odBoxOk 6
      ⟨2429, 2437, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_61 :
    pcp027_odBoxOk 6
      ⟨2437, 2445, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_62 :
    pcp027_odBoxOk 6
      ⟨2445, 2461, 256, 39, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_63 :
    pcp027_odBoxOk 6
      ⟨2461, 2477, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_64 :
    pcp027_odBoxOk 6
      ⟨2477, 2493, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_65 :
    pcp027_odBoxOk 6
      ⟨2493, 2509, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_66 :
    pcp027_odBoxOk 6
      ⟨2509, 2525, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_67 :
    pcp027_odBoxOk 6
      ⟨2525, 2541, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_68 :
    pcp027_odBoxOk 6
      ⟨2541, 2557, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_69 :
    pcp027_odBoxOk 6
      ⟨2557, 2573, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_70 :
    pcp027_odBoxOk 6
      ⟨2573, 2589, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_71 :
    pcp027_odBoxOk 6
      ⟨2589, 2605, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_72 :
    pcp027_odBoxOk 6
      ⟨2605, 2621, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_73 :
    pcp027_odBoxOk 6
      ⟨2621, 2637, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_74 :
    pcp027_odBoxOk 6
      ⟨2637, 2653, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_75 :
    pcp027_odBoxOk 6
      ⟨2653, 2669, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_76 :
    pcp027_odBoxOk 6
      ⟨2669, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_77 :
    pcp027_odBoxOk 6
      ⟨2685, 2701, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_78 :
    pcp027_odBoxOk 6
      ⟨2701, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_79 :
    pcp027_odBoxOk 6
      ⟨2717, 2733, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_80 :
    pcp027_odBoxOk 6
      ⟨2733, 2765, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_81 :
    pcp027_odBoxOk 6
      ⟨2765, 2797, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_82 :
    pcp027_odBoxOk 6
      ⟨2797, 2829, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_83 :
    pcp027_odBoxOk 6
      ⟨2829, 2861, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_84 :
    pcp027_odBoxOk 6
      ⟨2861, 2893, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_85 :
    pcp027_odBoxOk 6
      ⟨2893, 2925, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_86 :
    pcp027_odBoxOk 6
      ⟨2925, 2957, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_87 :
    pcp027_odBoxOk 6
      ⟨2957, 2989, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_88 :
    pcp027_odBoxOk 6
      ⟨2989, 3021, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_89 :
    pcp027_odBoxOk 6
      ⟨3021, 3053, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_90 :
    pcp027_odBoxOk 6
      ⟨3053, 3085, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_91 :
    pcp027_odBoxOk 6
      ⟨3085, 3117, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_92 :
    pcp027_odBoxOk 6
      ⟨3117, 3149, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_93 :
    pcp027_odBoxOk 6
      ⟨3149, 3181, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_94 :
    pcp027_odBoxOk 6
      ⟨3181, 3213, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_95 :
    pcp027_odBoxOk 6
      ⟨3213, 3277, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_96 :
    pcp027_odBoxOk 6
      ⟨3277, 3341, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_97 :
    pcp027_odBoxOk 6
      ⟨3341, 3405, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_98 :
    pcp027_odBoxOk 6
      ⟨3405, 3469, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_99 :
    pcp027_odBoxOk 6
      ⟨3469, 3533, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_100 :
    pcp027_odBoxOk 6
      ⟨3533, 3597, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_101 :
    pcp027_odBoxOk 6
      ⟨3597, 3661, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_102 :
    pcp027_odBoxOk 6
      ⟨3661, 3725, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_103 :
    pcp027_odBoxOk 6
      ⟨3725, 3789, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_104 :
    pcp027_odBoxOk 6
      ⟨3789, 3853, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_105 :
    pcp027_odBoxOk 6
      ⟨3853, 3917, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_106 :
    pcp027_odBoxOk 6
      ⟨3917, 3981, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_107 :
    pcp027_odBoxOk 6
      ⟨3981, 4045, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_108 :
    pcp027_odBoxOk 6
      ⟨4045, 4109, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_109 :
    pcp027_odBoxOk 6
      ⟨4109, 4237, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_110 :
    pcp027_odBoxOk 6
      ⟨4237, 4365, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_111 :
    pcp027_odBoxOk 6
      ⟨4365, 4493, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_112 :
    pcp027_odBoxOk 6
      ⟨4493, 4621, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_113 :
    pcp027_odBoxOk 6
      ⟨4621, 4749, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_114 :
    pcp027_odBoxOk 6
      ⟨4749, 4877, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_115 :
    pcp027_odBoxOk 6
      ⟨4877, 5005, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_116 :
    pcp027_odBoxOk 6
      ⟨5005, 5133, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_117 :
    pcp027_odBoxOk 6
      ⟨5133, 5261, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_118 :
    pcp027_odBoxOk 6
      ⟨5261, 5389, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_119 :
    pcp027_odBoxOk 6
      ⟨5389, 5517, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_120 :
    pcp027_odBoxOk 6
      ⟨5517, 5645, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_121 :
    pcp027_odBoxOk 6
      ⟨5645, 5773, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_122 :
    pcp027_odBoxOk 6
      ⟨5773, 5901, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_123 :
    pcp027_odBoxOk 6
      ⟨5901, 6157, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_124 :
    pcp027_odBoxOk 6
      ⟨6157, 6413, 256, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_125 :
    pcp027_odBoxOk 6
      ⟨6413, 6669, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_126 :
    pcp027_odBoxOk 6
      ⟨6669, 6925, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_127 :
    pcp027_odBoxOk 6
      ⟨6925, 7181, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_128 :
    pcp027_odBoxOk 6
      ⟨7181, 7437, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_129 :
    pcp027_odBoxOk 6
      ⟨7437, 7693, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_130 :
    pcp027_odBoxOk 6
      ⟨7693, 7949, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_131 :
    pcp027_odBoxOk 6
      ⟨7949, 8205, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_132 :
    pcp027_odBoxOk 6
      ⟨8205, 8461, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_133 :
    pcp027_odBoxOk 6
      ⟨8461, 8717, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_134 :
    pcp027_odBoxOk 6
      ⟨8717, 8973, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_135 :
    pcp027_odBoxOk 6
      ⟨8973, 9229, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_136 :
    pcp027_odBoxOk 6
      ⟨9229, 9485, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_137 :
    pcp027_odBoxOk 6
      ⟨9485, 9997, 256, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_138 :
    pcp027_odBoxOk 6
      ⟨9997, 10509, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_139 :
    pcp027_odBoxOk 6
      ⟨10509, 11021, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_140 :
    pcp027_odBoxOk 6
      ⟨11021, 11533, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_141 :
    pcp027_odBoxOk 6
      ⟨23066, 23821, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od6_s1_142 :
    pcp027_odBoxOk 6
      ⟨23821, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨2026, 2027, 256, 47, 13, 1, false⟩, ⟨2027, 2029, 256, 41, 13, 1, false⟩,
   ⟨2029, 2031, 256, 41, 13, 1, false⟩, ⟨2031, 2033, 256, 41, 12, 1, false⟩,
   ⟨2033, 2037, 256, 41, 15, 1, false⟩, ⟨2037, 2041, 256, 41, 13, 1, false⟩,
   ⟨2041, 2045, 256, 41, 12, 1, false⟩, ⟨2045, 2049, 256, 41, 12, 1, false⟩,
   ⟨2049, 2053, 256, 40, 11, 1, false⟩, ⟨2053, 2057, 256, 40, 11, 1, false⟩,
   ⟨2057, 2061, 256, 40, 11, 1, false⟩, ⟨2061, 2065, 256, 40, 11, 1, false⟩,
   ⟨2065, 2069, 256, 40, 11, 1, false⟩, ⟨2069, 2073, 256, 40, 11, 1, false⟩,
   ⟨2073, 2077, 256, 40, 11, 1, false⟩, ⟨2077, 2081, 256, 40, 10, 1, false⟩,
   ⟨2081, 2085, 256, 40, 10, 1, false⟩, ⟨2085, 2093, 256, 40, 14, 2, false⟩,
   ⟨2093, 2101, 256, 40, 12, 1, false⟩, ⟨2101, 2109, 256, 40, 12, 1, false⟩,
   ⟨2109, 2117, 256, 40, 11, 1, false⟩, ⟨2117, 2125, 256, 40, 11, 1, false⟩,
   ⟨2125, 2133, 256, 40, 11, 1, false⟩, ⟨2133, 2141, 256, 40, 11, 1, false⟩,
   ⟨2141, 2149, 256, 40, 11, 1, false⟩, ⟨2149, 2157, 256, 40, 10, 1, false⟩,
   ⟨2157, 2165, 256, 40, 10, 1, false⟩, ⟨2165, 2173, 256, 40, 10, 1, false⟩,
   ⟨2173, 2181, 256, 40, 10, 1, false⟩, ⟨2181, 2189, 256, 40, 10, 1, false⟩,
   ⟨2189, 2197, 256, 40, 10, 1, false⟩, ⟨2197, 2205, 256, 40, 10, 1, false⟩,
   ⟨2205, 2213, 256, 40, 10, 1, false⟩, ⟨2213, 2221, 256, 40, 10, 1, false⟩,
   ⟨2221, 2229, 256, 40, 10, 1, false⟩, ⟨2229, 2237, 256, 40, 10, 1, false⟩,
   ⟨2237, 2245, 256, 40, 10, 1, false⟩, ⟨2245, 2253, 256, 40, 10, 1, false⟩,
   ⟨2253, 2261, 256, 40, 10, 1, false⟩, ⟨2261, 2269, 256, 40, 10, 1, false⟩,
   ⟨2269, 2277, 256, 40, 10, 1, false⟩, ⟨2277, 2285, 256, 40, 9, 1, false⟩,
   ⟨2285, 2293, 256, 40, 9, 1, false⟩, ⟨2293, 2301, 256, 40, 9, 1, false⟩,
   ⟨2301, 2309, 256, 40, 9, 1, false⟩, ⟨2309, 2317, 256, 39, 9, 1, false⟩,
   ⟨2317, 2325, 256, 39, 9, 1, false⟩, ⟨2325, 2333, 256, 39, 9, 1, false⟩,
   ⟨2333, 2341, 256, 39, 9, 1, false⟩, ⟨2341, 2349, 256, 39, 9, 1, false⟩,
   ⟨2349, 2357, 256, 39, 9, 1, false⟩, ⟨2357, 2365, 256, 39, 9, 1, false⟩,
   ⟨2365, 2373, 256, 39, 9, 1, false⟩, ⟨2373, 2381, 256, 39, 9, 1, false⟩,
   ⟨2381, 2389, 256, 39, 9, 1, false⟩, ⟨2389, 2397, 256, 39, 9, 1, false⟩,
   ⟨2397, 2405, 256, 39, 9, 1, false⟩, ⟨2405, 2413, 256, 39, 9, 1, false⟩,
   ⟨2413, 2421, 256, 39, 9, 1, false⟩, ⟨2421, 2429, 256, 39, 9, 1, false⟩]
def pcp027_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨2429, 2437, 256, 39, 9, 1, false⟩, ⟨2437, 2445, 256, 39, 9, 1, false⟩,
   ⟨2445, 2461, 256, 39, 13, 1, false⟩, ⟨2461, 2477, 256, 39, 10, 1, false⟩,
   ⟨2477, 2493, 256, 39, 9, 1, false⟩, ⟨2493, 2509, 256, 39, 9, 1, false⟩,
   ⟨2509, 2525, 256, 39, 9, 1, false⟩, ⟨2525, 2541, 256, 39, 9, 1, false⟩,
   ⟨2541, 2557, 256, 39, 9, 1, false⟩, ⟨2557, 2573, 256, 39, 8, 1, false⟩,
   ⟨2573, 2589, 256, 38, 8, 1, false⟩, ⟨2589, 2605, 256, 38, 8, 1, false⟩,
   ⟨2605, 2621, 256, 38, 7, 1, false⟩, ⟨2621, 2637, 256, 38, 7, 1, false⟩,
   ⟨2637, 2653, 256, 38, 7, 1, false⟩, ⟨2653, 2669, 256, 38, 7, 1, false⟩,
   ⟨2669, 2685, 256, 38, 7, 1, false⟩, ⟨2685, 2701, 256, 38, 7, 1, false⟩,
   ⟨2701, 2717, 256, 38, 7, 1, false⟩, ⟨2717, 2733, 256, 38, 7, 1, false⟩,
   ⟨2733, 2765, 256, 38, 9, 1, false⟩, ⟨2765, 2797, 256, 38, 8, 1, false⟩,
   ⟨2797, 2829, 256, 38, 8, 1, false⟩, ⟨2829, 2861, 256, 37, 7, 1, false⟩,
   ⟨2861, 2893, 256, 37, 7, 1, false⟩, ⟨2893, 2925, 256, 37, 7, 1, false⟩,
   ⟨2925, 2957, 256, 37, 7, 1, false⟩, ⟨2957, 2989, 256, 37, 7, 1, false⟩,
   ⟨2989, 3021, 256, 37, 7, 1, false⟩, ⟨3021, 3053, 256, 37, 6, 1, false⟩,
   ⟨3053, 3085, 256, 37, 6, 1, false⟩, ⟨3085, 3117, 256, 36, 6, 1, false⟩,
   ⟨3117, 3149, 256, 36, 6, 1, false⟩, ⟨3149, 3181, 256, 36, 5, 1, false⟩,
   ⟨3181, 3213, 256, 36, 5, 1, false⟩, ⟨3213, 3277, 256, 36, 8, 1, false⟩,
   ⟨3277, 3341, 256, 36, 7, 1, false⟩, ⟨3341, 3405, 256, 35, 7, 1, false⟩,
   ⟨3405, 3469, 256, 35, 6, 1, false⟩, ⟨3469, 3533, 256, 35, 6, 1, false⟩,
   ⟨3533, 3597, 256, 35, 6, 1, false⟩, ⟨3597, 3661, 256, 34, 5, 1, false⟩,
   ⟨3661, 3725, 256, 34, 5, 1, false⟩, ⟨3725, 3789, 256, 34, 5, 1, false⟩,
   ⟨3789, 3853, 256, 34, 5, 1, false⟩, ⟨3853, 3917, 256, 33, 5, 1, false⟩,
   ⟨3917, 3981, 256, 33, 5, 1, false⟩, ⟨3981, 4045, 256, 33, 5, 1, false⟩,
   ⟨4045, 4109, 256, 33, 5, 1, false⟩, ⟨4109, 4237, 256, 32, 7, 1, false⟩,
   ⟨4237, 4365, 256, 32, 6, 1, false⟩, ⟨4365, 4493, 256, 31, 6, 1, false⟩,
   ⟨4493, 4621, 256, 31, 5, 1, false⟩, ⟨4621, 4749, 256, 30, 5, 1, false⟩,
   ⟨4749, 4877, 256, 30, 5, 1, false⟩, ⟨4877, 5005, 256, 29, 5, 1, false⟩,
   ⟨5005, 5133, 256, 29, 5, 1, false⟩, ⟨5133, 5261, 256, 28, 5, 1, false⟩,
   ⟨5261, 5389, 256, 28, 6, 0, false⟩, ⟨5389, 5517, 256, 27, 5, 0, false⟩]
def pcp027_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨5517, 5645, 256, 27, 5, 0, false⟩, ⟨5645, 5773, 256, 26, 5, 0, false⟩,
   ⟨5773, 5901, 256, 26, 5, 0, false⟩, ⟨5901, 6157, 256, 25, 6, 1, false⟩,
   ⟨6157, 6413, 256, 24, 5, 1, false⟩, ⟨6413, 6669, 256, 23, 6, 0, false⟩,
   ⟨6669, 6925, 256, 22, 5, 0, false⟩, ⟨6925, 7181, 256, 21, 5, 0, false⟩,
   ⟨7181, 7437, 256, 20, 5, 0, false⟩, ⟨7437, 7693, 256, 19, 5, 0, false⟩,
   ⟨7693, 7949, 256, 18, 5, 0, false⟩, ⟨7949, 8205, 256, 17, 4, 0, false⟩,
   ⟨8205, 8461, 256, 16, 4, 0, false⟩, ⟨8461, 8717, 256, 15, 4, 0, false⟩,
   ⟨8717, 8973, 256, 14, 4, 0, false⟩, ⟨8973, 9229, 256, 13, 4, 0, false⟩,
   ⟨9229, 9485, 256, 12, 4, 0, false⟩, ⟨9485, 9997, 256, 11, 6, 1, false⟩,
   ⟨9997, 10509, 256, 9, 6, 0, false⟩, ⟨10509, 11021, 256, 7, 5, 0, false⟩,
   ⟨11021, 11533, 256, 5, 5, 0, false⟩, ⟨23066, 23821, 512, 3, 3, 0, false⟩,
   ⟨23821, 24576, 512, 2, 2, 0, false⟩]
def pcp027_od6_s1_boxes : List OddFastBox :=
  pcp027_od6_s1_boxes_c0 ++ pcp027_od6_s1_boxes_c1 ++ pcp027_od6_s1_boxes_c2
private theorem pcp027_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      2429 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      2026 256 (pcp027_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_59 <|
  hr
private theorem pcp027_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      5517 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      2429 256 (pcp027_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_119 <|
  hr
private theorem pcp027_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      5517 256 pcp027_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od6_s1_142 <|
  checkOddSegFast_nil (by decide)
theorem pcp027_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 6 48 1 24576 512
      2026 256 pcp027_od6_s1_boxes = true :=
  pcp027_od6_s1_ok_s0 <|
  pcp027_od6_s1_ok_s1 <|
  pcp027_od6_s1_ok_last

theorem pcp027_od6_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 6
        2026 256 24576 512) :=
  pcp027_oddSeg 6 2026 256 (by decide) 24576 512 (by decide)
    pcp027_od6_s1_boxes rfl pcp027_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
