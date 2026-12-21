/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od4_s0_0 :
    pcp090_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_1 :
    pcp090_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_2 :
    pcp090_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_3 :
    pcp090_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_4 :
    pcp090_odBoxOk 4
      ⟨85, 87, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_5 :
    pcp090_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_6 :
    pcp090_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_7 :
    pcp090_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_8 :
    pcp090_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_9 :
    pcp090_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_10 :
    pcp090_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_11 :
    pcp090_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_12 :
    pcp090_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_13 :
    pcp090_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_14 :
    pcp090_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_15 :
    pcp090_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_16 :
    pcp090_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_17 :
    pcp090_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_18 :
    pcp090_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_19 :
    pcp090_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_20 :
    pcp090_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_21 :
    pcp090_odBoxOk 4
      ⟨776, 777, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s0_22 :
    pcp090_odBoxOk 4
      ⟨1554, 1555, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp090_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 85, 16, 43, 12, 4, true⟩, ⟨85, 87, 16, 43, 13, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩,
   ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩,
   ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 12, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨387, 388, 64, 42, 14, 1, false⟩,
   ⟨776, 777, 128, 42, 14, 1, false⟩, ⟨1554, 1555, 256, 48, 15, 1, false⟩]
theorem pcp090_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 1555 256 80 16 pcp090_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od4_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 4
        80 16 1555 256) :=
  pcp090_oddSeg 4 80 16 (by decide) 1555 256 (by decide)
    pcp090_od4_s0_boxes rfl pcp090_od4_s0_ok

theorem pcp090_od4_s1_0 :
    pcp090_odBoxOk 4
      ⟨1579, 1581, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_1 :
    pcp090_odBoxOk 4
      ⟨1581, 1585, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_2 :
    pcp090_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_3 :
    pcp090_odBoxOk 4
      ⟨1589, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_4 :
    pcp090_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_5 :
    pcp090_odBoxOk 4
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_6 :
    pcp090_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_7 :
    pcp090_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_8 :
    pcp090_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_9 :
    pcp090_odBoxOk 4
      ⟨1633, 1649, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_10 :
    pcp090_odBoxOk 4
      ⟨1649, 1665, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_11 :
    pcp090_odBoxOk 4
      ⟨1665, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_12 :
    pcp090_odBoxOk 4
      ⟨1681, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_13 :
    pcp090_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_14 :
    pcp090_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_15 :
    pcp090_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_16 :
    pcp090_odBoxOk 4
      ⟨1745, 1761, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_17 :
    pcp090_odBoxOk 4
      ⟨1761, 1777, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_18 :
    pcp090_odBoxOk 4
      ⟨1777, 1809, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_19 :
    pcp090_odBoxOk 4
      ⟨1809, 1841, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_20 :
    pcp090_odBoxOk 4
      ⟨1841, 1873, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_21 :
    pcp090_odBoxOk 4
      ⟨1873, 1905, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_22 :
    pcp090_odBoxOk 4
      ⟨1905, 1937, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_23 :
    pcp090_odBoxOk 4
      ⟨1937, 1969, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_24 :
    pcp090_odBoxOk 4
      ⟨1969, 2001, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_25 :
    pcp090_odBoxOk 4
      ⟨2001, 2033, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_26 :
    pcp090_odBoxOk 4
      ⟨2033, 2065, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_27 :
    pcp090_odBoxOk 4
      ⟨2065, 2097, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_28 :
    pcp090_odBoxOk 4
      ⟨2097, 2129, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_29 :
    pcp090_odBoxOk 4
      ⟨2129, 2161, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_30 :
    pcp090_odBoxOk 4
      ⟨2161, 2193, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_31 :
    pcp090_odBoxOk 4
      ⟨2193, 2225, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_32 :
    pcp090_odBoxOk 4
      ⟨2225, 2257, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_33 :
    pcp090_odBoxOk 4
      ⟨2257, 2289, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_34 :
    pcp090_odBoxOk 4
      ⟨2289, 2321, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_35 :
    pcp090_odBoxOk 4
      ⟨2321, 2353, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_36 :
    pcp090_odBoxOk 4
      ⟨2353, 2385, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_37 :
    pcp090_odBoxOk 4
      ⟨2385, 2417, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_38 :
    pcp090_odBoxOk 4
      ⟨2417, 2449, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_39 :
    pcp090_odBoxOk 4
      ⟨2449, 2481, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_40 :
    pcp090_odBoxOk 4
      ⟨2481, 2513, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_41 :
    pcp090_odBoxOk 4
      ⟨2513, 2545, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_42 :
    pcp090_odBoxOk 4
      ⟨2545, 2577, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_43 :
    pcp090_odBoxOk 4
      ⟨2577, 2609, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_44 :
    pcp090_odBoxOk 4
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_45 :
    pcp090_odBoxOk 4
      ⟨2625, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_46 :
    pcp090_odBoxOk 4
      ⟨2641, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_47 :
    pcp090_odBoxOk 4
      ⟨2657, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_48 :
    pcp090_odBoxOk 4
      ⟨2673, 2689, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_49 :
    pcp090_odBoxOk 4
      ⟨2689, 2705, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_50 :
    pcp090_odBoxOk 4
      ⟨2705, 2721, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_51 :
    pcp090_odBoxOk 4
      ⟨2721, 2737, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_52 :
    pcp090_odBoxOk 4
      ⟨2737, 2753, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_53 :
    pcp090_odBoxOk 4
      ⟨2753, 2769, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_54 :
    pcp090_odBoxOk 4
      ⟨2769, 2785, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_55 :
    pcp090_odBoxOk 4
      ⟨2785, 2801, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_56 :
    pcp090_odBoxOk 4
      ⟨2801, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_57 :
    pcp090_odBoxOk 4
      ⟨2817, 2833, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_58 :
    pcp090_odBoxOk 4
      ⟨2833, 2849, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_59 :
    pcp090_odBoxOk 4
      ⟨2849, 2865, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_60 :
    pcp090_odBoxOk 4
      ⟨2865, 2881, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_61 :
    pcp090_odBoxOk 4
      ⟨2881, 2897, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_62 :
    pcp090_odBoxOk 4
      ⟨2897, 2913, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_63 :
    pcp090_odBoxOk 4
      ⟨2913, 2929, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_64 :
    pcp090_odBoxOk 4
      ⟨2929, 2945, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_65 :
    pcp090_odBoxOk 4
      ⟨2945, 2961, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_66 :
    pcp090_odBoxOk 4
      ⟨2961, 2977, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_67 :
    pcp090_odBoxOk 4
      ⟨2977, 2993, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_68 :
    pcp090_odBoxOk 4
      ⟨2993, 3009, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_69 :
    pcp090_odBoxOk 4
      ⟨3009, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_70 :
    pcp090_odBoxOk 4
      ⟨3041, 3073, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_71 :
    pcp090_odBoxOk 4
      ⟨3073, 3105, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_72 :
    pcp090_odBoxOk 4
      ⟨3105, 3137, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_73 :
    pcp090_odBoxOk 4
      ⟨3137, 3169, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_74 :
    pcp090_odBoxOk 4
      ⟨3169, 3201, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_75 :
    pcp090_odBoxOk 4
      ⟨3201, 3233, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_76 :
    pcp090_odBoxOk 4
      ⟨3233, 3265, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_77 :
    pcp090_odBoxOk 4
      ⟨3265, 3297, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_78 :
    pcp090_odBoxOk 4
      ⟨3297, 3329, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_79 :
    pcp090_odBoxOk 4
      ⟨3329, 3361, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_80 :
    pcp090_odBoxOk 4
      ⟨3361, 3425, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_81 :
    pcp090_odBoxOk 4
      ⟨3425, 3489, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_82 :
    pcp090_odBoxOk 4
      ⟨3489, 3553, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_83 :
    pcp090_odBoxOk 4
      ⟨3553, 3617, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_84 :
    pcp090_odBoxOk 4
      ⟨3617, 3681, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_85 :
    pcp090_odBoxOk 4
      ⟨3681, 3745, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_86 :
    pcp090_odBoxOk 4
      ⟨3745, 3809, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_87 :
    pcp090_odBoxOk 4
      ⟨3809, 3873, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_88 :
    pcp090_odBoxOk 4
      ⟨3873, 3937, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_89 :
    pcp090_odBoxOk 4
      ⟨3937, 4001, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_90 :
    pcp090_odBoxOk 4
      ⟨4001, 4065, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_91 :
    pcp090_odBoxOk 4
      ⟨4065, 4129, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_92 :
    pcp090_odBoxOk 4
      ⟨4129, 4257, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_93 :
    pcp090_odBoxOk 4
      ⟨4257, 4385, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_94 :
    pcp090_odBoxOk 4
      ⟨4385, 4513, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_95 :
    pcp090_odBoxOk 4
      ⟨4513, 4641, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_96 :
    pcp090_odBoxOk 4
      ⟨4641, 4769, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_97 :
    pcp090_odBoxOk 4
      ⟨4769, 4897, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_98 :
    pcp090_odBoxOk 4
      ⟨4897, 5025, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_99 :
    pcp090_odBoxOk 4
      ⟨5025, 5153, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_100 :
    pcp090_odBoxOk 4
      ⟨5153, 5281, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_101 :
    pcp090_odBoxOk 4
      ⟨5281, 5409, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_102 :
    pcp090_odBoxOk 4
      ⟨5409, 5537, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_103 :
    pcp090_odBoxOk 4
      ⟨5537, 5665, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_104 :
    pcp090_odBoxOk 4
      ⟨5665, 5793, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_105 :
    pcp090_odBoxOk 4
      ⟨5793, 6049, 256, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_106 :
    pcp090_odBoxOk 4
      ⟨6049, 6305, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_107 :
    pcp090_odBoxOk 4
      ⟨6305, 6561, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_108 :
    pcp090_odBoxOk 4
      ⟨6561, 6817, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_109 :
    pcp090_odBoxOk 4
      ⟨6817, 7073, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_110 :
    pcp090_odBoxOk 4
      ⟨7073, 7329, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_111 :
    pcp090_odBoxOk 4
      ⟨7329, 7585, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_112 :
    pcp090_odBoxOk 4
      ⟨7585, 7841, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_113 :
    pcp090_odBoxOk 4
      ⟨7841, 8097, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_114 :
    pcp090_odBoxOk 4
      ⟨8097, 8353, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_115 :
    pcp090_odBoxOk 4
      ⟨8353, 8609, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_116 :
    pcp090_odBoxOk 4
      ⟨8609, 8865, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_117 :
    pcp090_odBoxOk 4
      ⟨8865, 9121, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_118 :
    pcp090_odBoxOk 4
      ⟨9121, 9633, 256, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_119 :
    pcp090_odBoxOk 4
      ⟨9633, 10145, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_120 :
    pcp090_odBoxOk 4
      ⟨10145, 10657, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_121 :
    pcp090_odBoxOk 4
      ⟨10657, 11169, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_122 :
    pcp090_odBoxOk 4
      ⟨11169, 11681, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od4_s1_123 :
    pcp090_odBoxOk 4
      ⟨11681, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1579, 1581, 256, 42, 14, 1, false⟩, ⟨1581, 1585, 256, 42, 14, 1, false⟩,
   ⟨1585, 1589, 256, 42, 12, 1, false⟩, ⟨1589, 1593, 256, 42, 12, 1, false⟩,
   ⟨1593, 1601, 256, 42, 13, 1, false⟩, ⟨1601, 1609, 256, 42, 11, 1, false⟩,
   ⟨1609, 1617, 256, 42, 11, 1, false⟩, ⟨1617, 1625, 256, 42, 10, 1, false⟩,
   ⟨1625, 1633, 256, 42, 10, 1, false⟩, ⟨1633, 1649, 256, 42, 12, 1, false⟩,
   ⟨1649, 1665, 256, 42, 11, 1, false⟩, ⟨1665, 1681, 256, 42, 10, 1, false⟩,
   ⟨1681, 1697, 256, 42, 9, 1, false⟩, ⟨1697, 1713, 256, 42, 9, 1, false⟩,
   ⟨1713, 1729, 256, 42, 9, 1, false⟩, ⟨1729, 1745, 256, 42, 9, 1, false⟩,
   ⟨1745, 1761, 256, 42, 8, 1, false⟩, ⟨1761, 1777, 256, 42, 8, 1, false⟩,
   ⟨1777, 1809, 256, 42, 11, 1, false⟩, ⟨1809, 1841, 256, 41, 9, 1, false⟩,
   ⟨1841, 1873, 256, 41, 9, 1, false⟩, ⟨1873, 1905, 256, 41, 9, 1, false⟩,
   ⟨1905, 1937, 256, 41, 8, 1, false⟩, ⟨1937, 1969, 256, 41, 8, 1, false⟩,
   ⟨1969, 2001, 256, 41, 8, 1, false⟩, ⟨2001, 2033, 256, 41, 8, 1, false⟩,
   ⟨2033, 2065, 256, 41, 8, 1, false⟩, ⟨2065, 2097, 256, 40, 8, 1, false⟩,
   ⟨2097, 2129, 256, 40, 7, 1, false⟩, ⟨2129, 2161, 256, 40, 7, 1, false⟩,
   ⟨2161, 2193, 256, 40, 7, 1, false⟩, ⟨2193, 2225, 256, 40, 7, 1, false⟩,
   ⟨2225, 2257, 256, 40, 7, 1, false⟩, ⟨2257, 2289, 256, 40, 7, 1, false⟩,
   ⟨2289, 2321, 256, 40, 7, 1, false⟩, ⟨2321, 2353, 256, 39, 7, 1, false⟩,
   ⟨2353, 2385, 256, 39, 8, 1, false⟩, ⟨2385, 2417, 256, 39, 8, 1, false⟩,
   ⟨2417, 2449, 256, 39, 8, 1, false⟩, ⟨2449, 2481, 256, 39, 8, 1, false⟩,
   ⟨2481, 2513, 256, 39, 8, 1, false⟩, ⟨2513, 2545, 256, 39, 8, 1, false⟩,
   ⟨2545, 2577, 256, 39, 9, 1, false⟩, ⟨2577, 2609, 256, 38, 9, 1, false⟩,
   ⟨2609, 2625, 256, 38, 7, 1, false⟩, ⟨2625, 2641, 256, 38, 7, 1, false⟩,
   ⟨2641, 2657, 256, 38, 7, 1, false⟩, ⟨2657, 2673, 256, 38, 7, 1, false⟩,
   ⟨2673, 2689, 256, 38, 8, 1, false⟩, ⟨2689, 2705, 256, 38, 8, 1, false⟩,
   ⟨2705, 2721, 256, 38, 8, 1, false⟩, ⟨2721, 2737, 256, 38, 8, 1, false⟩,
   ⟨2737, 2753, 256, 38, 8, 1, false⟩, ⟨2753, 2769, 256, 38, 8, 1, false⟩,
   ⟨2769, 2785, 256, 38, 8, 1, false⟩, ⟨2785, 2801, 256, 38, 9, 1, false⟩,
   ⟨2801, 2817, 256, 38, 9, 1, false⟩, ⟨2817, 2833, 256, 37, 9, 1, false⟩,
   ⟨2833, 2849, 256, 37, 9, 1, false⟩, ⟨2849, 2865, 256, 37, 8, 1, false⟩]
def pcp090_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨2865, 2881, 256, 37, 8, 1, false⟩, ⟨2881, 2897, 256, 37, 8, 1, false⟩,
   ⟨2897, 2913, 256, 37, 8, 1, false⟩, ⟨2913, 2929, 256, 37, 8, 1, false⟩,
   ⟨2929, 2945, 256, 37, 8, 1, false⟩, ⟨2945, 2961, 256, 37, 8, 1, false⟩,
   ⟨2961, 2977, 256, 37, 7, 1, false⟩, ⟨2977, 2993, 256, 37, 7, 1, false⟩,
   ⟨2993, 3009, 256, 37, 7, 1, false⟩, ⟨3009, 3041, 256, 37, 9, 1, false⟩,
   ⟨3041, 3073, 256, 37, 8, 1, false⟩, ⟨3073, 3105, 256, 36, 8, 1, false⟩,
   ⟨3105, 3137, 256, 36, 7, 1, false⟩, ⟨3137, 3169, 256, 36, 7, 1, false⟩,
   ⟨3169, 3201, 256, 36, 7, 1, false⟩, ⟨3201, 3233, 256, 36, 7, 1, false⟩,
   ⟨3233, 3265, 256, 36, 6, 1, false⟩, ⟨3265, 3297, 256, 36, 6, 1, false⟩,
   ⟨3297, 3329, 256, 36, 6, 1, false⟩, ⟨3329, 3361, 256, 35, 6, 1, false⟩,
   ⟨3361, 3425, 256, 35, 8, 1, false⟩, ⟨3425, 3489, 256, 35, 7, 1, false⟩,
   ⟨3489, 3553, 256, 35, 7, 1, false⟩, ⟨3553, 3617, 256, 35, 6, 1, false⟩,
   ⟨3617, 3681, 256, 34, 6, 1, false⟩, ⟨3681, 3745, 256, 34, 6, 1, false⟩,
   ⟨3745, 3809, 256, 34, 6, 1, false⟩, ⟨3809, 3873, 256, 34, 5, 1, false⟩,
   ⟨3873, 3937, 256, 33, 5, 1, false⟩, ⟨3937, 4001, 256, 33, 5, 1, false⟩,
   ⟨4001, 4065, 256, 33, 5, 1, false⟩, ⟨4065, 4129, 256, 33, 5, 1, false⟩,
   ⟨4129, 4257, 256, 32, 7, 1, false⟩, ⟨4257, 4385, 256, 32, 6, 1, false⟩,
   ⟨4385, 4513, 256, 31, 6, 1, false⟩, ⟨4513, 4641, 256, 31, 6, 1, false⟩,
   ⟨4641, 4769, 256, 30, 5, 1, false⟩, ⟨4769, 4897, 256, 30, 5, 1, false⟩,
   ⟨4897, 5025, 256, 29, 5, 1, false⟩, ⟨5025, 5153, 256, 29, 5, 1, false⟩,
   ⟨5153, 5281, 256, 28, 5, 1, false⟩, ⟨5281, 5409, 256, 28, 6, 0, false⟩,
   ⟨5409, 5537, 256, 27, 5, 0, false⟩, ⟨5537, 5665, 256, 27, 5, 0, false⟩,
   ⟨5665, 5793, 256, 26, 5, 0, false⟩, ⟨5793, 6049, 256, 26, 7, 1, false⟩,
   ⟨6049, 6305, 256, 25, 6, 1, false⟩, ⟨6305, 6561, 256, 24, 7, 0, false⟩,
   ⟨6561, 6817, 256, 23, 6, 0, false⟩, ⟨6817, 7073, 256, 22, 5, 0, false⟩,
   ⟨7073, 7329, 256, 21, 5, 0, false⟩, ⟨7329, 7585, 256, 20, 5, 0, false⟩,
   ⟨7585, 7841, 256, 19, 5, 0, false⟩, ⟨7841, 8097, 256, 18, 5, 0, false⟩,
   ⟨8097, 8353, 256, 17, 4, 0, false⟩, ⟨8353, 8609, 256, 16, 4, 0, false⟩,
   ⟨8609, 8865, 256, 15, 4, 0, false⟩, ⟨8865, 9121, 256, 14, 4, 0, false⟩,
   ⟨9121, 9633, 256, 13, 7, 1, false⟩, ⟨9633, 10145, 256, 11, 6, 0, false⟩]
def pcp090_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨10145, 10657, 256, 9, 6, 0, false⟩, ⟨10657, 11169, 256, 7, 5, 0, false⟩,
   ⟨11169, 11681, 256, 5, 4, 0, false⟩, ⟨11681, 12288, 256, 3, 3, 0, false⟩]
def pcp090_od4_s1_boxes : List OddFastBox :=
  pcp090_od4_s1_boxes_c0 ++ pcp090_od4_s1_boxes_c1 ++ pcp090_od4_s1_boxes_c2
private theorem pcp090_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      2865 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      1579 256 (pcp090_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_59 <|
  hr
private theorem pcp090_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      10145 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      2865 256 (pcp090_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_119 <|
  hr
private theorem pcp090_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      10145 256 pcp090_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od4_s1_123 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 4 48 1 12288 256
      1579 256 pcp090_od4_s1_boxes = true :=
  pcp090_od4_s1_ok_s0 <|
  pcp090_od4_s1_ok_s1 <|
  pcp090_od4_s1_ok_last

theorem pcp090_od4_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 4
        1579 256 12288 256) :=
  pcp090_oddSeg 4 1579 256 (by decide) 12288 256 (by decide)
    pcp090_od4_s1_boxes rfl pcp090_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
