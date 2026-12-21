/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP035Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[533/400,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp035_od4_s0_0 :
    pcp035_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_1 :
    pcp035_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_2 :
    pcp035_odBoxOk 4
      ⟨82, 83, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_3 :
    pcp035_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_4 :
    pcp035_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_5 :
    pcp035_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_6 :
    pcp035_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_7 :
    pcp035_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_8 :
    pcp035_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_9 :
    pcp035_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_10 :
    pcp035_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_11 :
    pcp035_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_12 :
    pcp035_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_13 :
    pcp035_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_14 :
    pcp035_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_15 :
    pcp035_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_16 :
    pcp035_odBoxOk 4
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_17 :
    pcp035_odBoxOk 4
      ⟨1468, 1469, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_18 :
    pcp035_odBoxOk 4
      ⟨2938, 2939, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s0_19 :
    pcp035_odBoxOk 4
      ⟨2939, 2940, 512, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp035_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 11, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨366, 367, 64, 43, 13, 1, false⟩,
   ⟨1468, 1469, 256, 49, 13, 1, false⟩, ⟨2938, 2939, 512, 49, 13, 1, false⟩,
   ⟨2939, 2940, 512, 49, 17, 1, false⟩]
theorem pcp035_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 4 48 1 2940 512 80 16 pcp035_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp035_od4_s0 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 4
        80 16 2940 512) :=
  pcp035_oddSeg 4 80 16 (by decide) 2940 512 (by decide)
    pcp035_od4_s0_boxes rfl pcp035_od4_s0_ok

theorem pcp035_od4_s1_0 :
    pcp035_odBoxOk 4
      ⟨1650, 1651, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_1 :
    pcp035_odBoxOk 4
      ⟨1651, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_2 :
    pcp035_odBoxOk 4
      ⟨1653, 1657, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_3 :
    pcp035_odBoxOk 4
      ⟨1657, 1665, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_4 :
    pcp035_odBoxOk 4
      ⟨1665, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_5 :
    pcp035_odBoxOk 4
      ⟨1673, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_6 :
    pcp035_odBoxOk 4
      ⟨1681, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_7 :
    pcp035_odBoxOk 4
      ⟨1689, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_8 :
    pcp035_odBoxOk 4
      ⟨1697, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_9 :
    pcp035_odBoxOk 4
      ⟨1705, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_10 :
    pcp035_odBoxOk 4
      ⟨1713, 1729, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_11 :
    pcp035_odBoxOk 4
      ⟨1729, 1745, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_12 :
    pcp035_odBoxOk 4
      ⟨1745, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_13 :
    pcp035_odBoxOk 4
      ⟨1761, 1777, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_14 :
    pcp035_odBoxOk 4
      ⟨1777, 1793, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_15 :
    pcp035_odBoxOk 4
      ⟨1793, 1809, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_16 :
    pcp035_odBoxOk 4
      ⟨1809, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_17 :
    pcp035_odBoxOk 4
      ⟨1825, 1841, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_18 :
    pcp035_odBoxOk 4
      ⟨1841, 1857, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_19 :
    pcp035_odBoxOk 4
      ⟨1857, 1873, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_20 :
    pcp035_odBoxOk 4
      ⟨1873, 1889, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_21 :
    pcp035_odBoxOk 4
      ⟨1889, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_22 :
    pcp035_odBoxOk 4
      ⟨1905, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_23 :
    pcp035_odBoxOk 4
      ⟨1921, 1937, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_24 :
    pcp035_odBoxOk 4
      ⟨1937, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_25 :
    pcp035_odBoxOk 4
      ⟨1953, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_26 :
    pcp035_odBoxOk 4
      ⟨1969, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_27 :
    pcp035_odBoxOk 4
      ⟨1985, 2001, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_28 :
    pcp035_odBoxOk 4
      ⟨2001, 2017, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_29 :
    pcp035_odBoxOk 4
      ⟨2017, 2033, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_30 :
    pcp035_odBoxOk 4
      ⟨2033, 2049, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_31 :
    pcp035_odBoxOk 4
      ⟨2049, 2081, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_32 :
    pcp035_odBoxOk 4
      ⟨2081, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_33 :
    pcp035_odBoxOk 4
      ⟨2113, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_34 :
    pcp035_odBoxOk 4
      ⟨2145, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_35 :
    pcp035_odBoxOk 4
      ⟨2177, 2209, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_36 :
    pcp035_odBoxOk 4
      ⟨2209, 2241, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_37 :
    pcp035_odBoxOk 4
      ⟨2241, 2273, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_38 :
    pcp035_odBoxOk 4
      ⟨2273, 2305, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_39 :
    pcp035_odBoxOk 4
      ⟨2305, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_40 :
    pcp035_odBoxOk 4
      ⟨2337, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_41 :
    pcp035_odBoxOk 4
      ⟨2369, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_42 :
    pcp035_odBoxOk 4
      ⟨2401, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_43 :
    pcp035_odBoxOk 4
      ⟨2433, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_44 :
    pcp035_odBoxOk 4
      ⟨2465, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_45 :
    pcp035_odBoxOk 4
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_46 :
    pcp035_odBoxOk 4
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_47 :
    pcp035_odBoxOk 4
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_48 :
    pcp035_odBoxOk 4
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_49 :
    pcp035_odBoxOk 4
      ⟨2625, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_50 :
    pcp035_odBoxOk 4
      ⟨2657, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_51 :
    pcp035_odBoxOk 4
      ⟨2689, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_52 :
    pcp035_odBoxOk 4
      ⟨2721, 2753, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_53 :
    pcp035_odBoxOk 4
      ⟨2753, 2785, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_54 :
    pcp035_odBoxOk 4
      ⟨2785, 2817, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_55 :
    pcp035_odBoxOk 4
      ⟨2817, 2849, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_56 :
    pcp035_odBoxOk 4
      ⟨2849, 2881, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_57 :
    pcp035_odBoxOk 4
      ⟨2881, 2913, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_58 :
    pcp035_odBoxOk 4
      ⟨2913, 2945, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_59 :
    pcp035_odBoxOk 4
      ⟨2945, 2977, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_60 :
    pcp035_odBoxOk 4
      ⟨2977, 3009, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_61 :
    pcp035_odBoxOk 4
      ⟨3009, 3041, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_62 :
    pcp035_odBoxOk 4
      ⟨3041, 3073, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_63 :
    pcp035_odBoxOk 4
      ⟨3073, 3105, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_64 :
    pcp035_odBoxOk 4
      ⟨3105, 3137, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_65 :
    pcp035_odBoxOk 4
      ⟨3137, 3169, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_66 :
    pcp035_odBoxOk 4
      ⟨3169, 3201, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_67 :
    pcp035_odBoxOk 4
      ⟨3201, 3265, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_68 :
    pcp035_odBoxOk 4
      ⟨3265, 3329, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_69 :
    pcp035_odBoxOk 4
      ⟨3329, 3393, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_70 :
    pcp035_odBoxOk 4
      ⟨3393, 3457, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_71 :
    pcp035_odBoxOk 4
      ⟨3457, 3521, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_72 :
    pcp035_odBoxOk 4
      ⟨3521, 3585, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_73 :
    pcp035_odBoxOk 4
      ⟨3585, 3649, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_74 :
    pcp035_odBoxOk 4
      ⟨3649, 3713, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_75 :
    pcp035_odBoxOk 4
      ⟨3713, 3777, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_76 :
    pcp035_odBoxOk 4
      ⟨3777, 3841, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_77 :
    pcp035_odBoxOk 4
      ⟨3841, 3905, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_78 :
    pcp035_odBoxOk 4
      ⟨3905, 3969, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_79 :
    pcp035_odBoxOk 4
      ⟨3969, 4033, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_80 :
    pcp035_odBoxOk 4
      ⟨4033, 4097, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_81 :
    pcp035_odBoxOk 4
      ⟨4097, 4161, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_82 :
    pcp035_odBoxOk 4
      ⟨4161, 4225, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_83 :
    pcp035_odBoxOk 4
      ⟨4225, 4289, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_84 :
    pcp035_odBoxOk 4
      ⟨4289, 4417, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_85 :
    pcp035_odBoxOk 4
      ⟨4417, 4545, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_86 :
    pcp035_odBoxOk 4
      ⟨4545, 4673, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_87 :
    pcp035_odBoxOk 4
      ⟨4673, 4801, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_88 :
    pcp035_odBoxOk 4
      ⟨4801, 4929, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_89 :
    pcp035_odBoxOk 4
      ⟨4929, 5057, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_90 :
    pcp035_odBoxOk 4
      ⟨5057, 5185, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_91 :
    pcp035_odBoxOk 4
      ⟨5185, 5313, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_92 :
    pcp035_odBoxOk 4
      ⟨5313, 5441, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_93 :
    pcp035_odBoxOk 4
      ⟨5441, 5569, 256, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_94 :
    pcp035_odBoxOk 4
      ⟨5569, 5697, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_95 :
    pcp035_odBoxOk 4
      ⟨5697, 5825, 256, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_96 :
    pcp035_odBoxOk 4
      ⟨5825, 5953, 256, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_97 :
    pcp035_odBoxOk 4
      ⟨5953, 6081, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_98 :
    pcp035_odBoxOk 4
      ⟨6081, 6209, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_99 :
    pcp035_odBoxOk 4
      ⟨6209, 6465, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_100 :
    pcp035_odBoxOk 4
      ⟨6465, 6721, 256, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_101 :
    pcp035_odBoxOk 4
      ⟨6721, 6977, 256, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_102 :
    pcp035_odBoxOk 4
      ⟨6977, 7233, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_103 :
    pcp035_odBoxOk 4
      ⟨7233, 7489, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_104 :
    pcp035_odBoxOk 4
      ⟨7489, 7745, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_105 :
    pcp035_odBoxOk 4
      ⟨7745, 8001, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_106 :
    pcp035_odBoxOk 4
      ⟨8001, 8257, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_107 :
    pcp035_odBoxOk 4
      ⟨8257, 8513, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_108 :
    pcp035_odBoxOk 4
      ⟨8513, 8769, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_109 :
    pcp035_odBoxOk 4
      ⟨8769, 9025, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_110 :
    pcp035_odBoxOk 4
      ⟨9025, 9281, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_111 :
    pcp035_odBoxOk 4
      ⟨9281, 9537, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_112 :
    pcp035_odBoxOk 4
      ⟨9537, 9793, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_113 :
    pcp035_odBoxOk 4
      ⟨9793, 10049, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_114 :
    pcp035_odBoxOk 4
      ⟨10049, 10561, 256, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_115 :
    pcp035_odBoxOk 4
      ⟨10561, 11073, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_116 :
    pcp035_odBoxOk 4
      ⟨11073, 11585, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_117 :
    pcp035_odBoxOk 4
      ⟨23170, 23873, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od4_s1_118 :
    pcp035_odBoxOk 4
      ⟨23873, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp035_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1650, 1651, 256, 48, 11, 1, false⟩, ⟨1651, 1653, 256, 42, 11, 1, false⟩,
   ⟨1653, 1657, 256, 42, 11, 1, false⟩, ⟨1657, 1665, 256, 42, 13, 1, false⟩,
   ⟨1665, 1673, 256, 42, 11, 1, false⟩, ⟨1673, 1681, 256, 42, 10, 1, false⟩,
   ⟨1681, 1689, 256, 42, 10, 1, false⟩, ⟨1689, 1697, 256, 42, 9, 1, false⟩,
   ⟨1697, 1705, 256, 42, 9, 1, false⟩, ⟨1705, 1713, 256, 42, 9, 1, false⟩,
   ⟨1713, 1729, 256, 42, 11, 1, false⟩, ⟨1729, 1745, 256, 42, 10, 1, false⟩,
   ⟨1745, 1761, 256, 42, 9, 1, false⟩, ⟨1761, 1777, 256, 42, 9, 1, false⟩,
   ⟨1777, 1793, 256, 42, 9, 1, false⟩, ⟨1793, 1809, 256, 41, 9, 1, false⟩,
   ⟨1809, 1825, 256, 41, 9, 1, false⟩, ⟨1825, 1841, 256, 41, 9, 1, false⟩,
   ⟨1841, 1857, 256, 41, 8, 1, false⟩, ⟨1857, 1873, 256, 41, 8, 1, false⟩,
   ⟨1873, 1889, 256, 41, 8, 1, false⟩, ⟨1889, 1905, 256, 41, 7, 1, false⟩,
   ⟨1905, 1921, 256, 41, 7, 1, false⟩, ⟨1921, 1937, 256, 41, 7, 1, false⟩,
   ⟨1937, 1953, 256, 41, 7, 1, false⟩, ⟨1953, 1969, 256, 41, 7, 1, false⟩,
   ⟨1969, 1985, 256, 41, 7, 1, false⟩, ⟨1985, 2001, 256, 41, 7, 1, false⟩,
   ⟨2001, 2017, 256, 41, 7, 1, false⟩, ⟨2017, 2033, 256, 41, 7, 1, false⟩,
   ⟨2033, 2049, 256, 41, 7, 1, false⟩, ⟨2049, 2081, 256, 40, 11, 1, false⟩,
   ⟨2081, 2113, 256, 40, 9, 1, false⟩, ⟨2113, 2145, 256, 40, 9, 1, false⟩,
   ⟨2145, 2177, 256, 40, 9, 1, false⟩, ⟨2177, 2209, 256, 40, 9, 1, false⟩,
   ⟨2209, 2241, 256, 40, 8, 1, false⟩, ⟨2241, 2273, 256, 40, 8, 1, false⟩,
   ⟨2273, 2305, 256, 40, 8, 1, false⟩, ⟨2305, 2337, 256, 39, 7, 1, false⟩,
   ⟨2337, 2369, 256, 39, 7, 1, false⟩, ⟨2369, 2401, 256, 39, 7, 1, false⟩,
   ⟨2401, 2433, 256, 39, 7, 1, false⟩, ⟨2433, 2465, 256, 39, 7, 1, false⟩,
   ⟨2465, 2497, 256, 39, 7, 1, false⟩, ⟨2497, 2529, 256, 39, 7, 1, false⟩,
   ⟨2529, 2561, 256, 39, 7, 1, false⟩, ⟨2561, 2593, 256, 38, 7, 1, false⟩,
   ⟨2593, 2625, 256, 38, 7, 1, false⟩, ⟨2625, 2657, 256, 38, 7, 1, false⟩,
   ⟨2657, 2689, 256, 38, 7, 1, false⟩, ⟨2689, 2721, 256, 38, 7, 1, false⟩,
   ⟨2721, 2753, 256, 38, 7, 1, false⟩, ⟨2753, 2785, 256, 38, 7, 1, false⟩,
   ⟨2785, 2817, 256, 38, 7, 1, false⟩, ⟨2817, 2849, 256, 37, 7, 1, false⟩,
   ⟨2849, 2881, 256, 37, 7, 1, false⟩, ⟨2881, 2913, 256, 37, 6, 1, false⟩,
   ⟨2913, 2945, 256, 37, 6, 1, false⟩, ⟨2945, 2977, 256, 37, 6, 1, false⟩]
def pcp035_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨2977, 3009, 256, 37, 6, 1, false⟩, ⟨3009, 3041, 256, 37, 5, 1, false⟩,
   ⟨3041, 3073, 256, 37, 5, 1, false⟩, ⟨3073, 3105, 256, 36, 5, 1, false⟩,
   ⟨3105, 3137, 256, 36, 5, 1, false⟩, ⟨3137, 3169, 256, 36, 5, 1, false⟩,
   ⟨3169, 3201, 256, 36, 5, 1, false⟩, ⟨3201, 3265, 256, 36, 11, 1, false⟩,
   ⟨3265, 3329, 256, 36, 7, 1, false⟩, ⟨3329, 3393, 256, 35, 7, 1, false⟩,
   ⟨3393, 3457, 256, 35, 7, 1, false⟩, ⟨3457, 3521, 256, 35, 6, 1, false⟩,
   ⟨3521, 3585, 256, 35, 5, 1, false⟩, ⟨3585, 3649, 256, 34, 5, 1, false⟩,
   ⟨3649, 3713, 256, 34, 5, 1, false⟩, ⟨3713, 3777, 256, 34, 5, 1, false⟩,
   ⟨3777, 3841, 256, 34, 5, 1, false⟩, ⟨3841, 3905, 256, 33, 5, 1, false⟩,
   ⟨3905, 3969, 256, 33, 5, 1, false⟩, ⟨3969, 4033, 256, 33, 5, 1, false⟩,
   ⟨4033, 4097, 256, 33, 5, 1, false⟩, ⟨4097, 4161, 256, 32, 5, 1, false⟩,
   ⟨4161, 4225, 256, 32, 5, 1, false⟩, ⟨4225, 4289, 256, 32, 5, 1, false⟩,
   ⟨4289, 4417, 256, 32, 7, 1, false⟩, ⟨4417, 4545, 256, 31, 6, 1, false⟩,
   ⟨4545, 4673, 256, 31, 5, 1, false⟩, ⟨4673, 4801, 256, 30, 5, 1, false⟩,
   ⟨4801, 4929, 256, 30, 5, 1, false⟩, ⟨4929, 5057, 256, 29, 5, 1, false⟩,
   ⟨5057, 5185, 256, 29, 5, 1, false⟩, ⟨5185, 5313, 256, 28, 5, 1, false⟩,
   ⟨5313, 5441, 256, 28, 5, 1, false⟩, ⟨5441, 5569, 256, 27, 5, 1, false⟩,
   ⟨5569, 5697, 256, 27, 4, 1, false⟩, ⟨5697, 5825, 256, 26, 4, 1, false⟩,
   ⟨5825, 5953, 256, 26, 4, 1, false⟩, ⟨5953, 6081, 256, 25, 6, 0, false⟩,
   ⟨6081, 6209, 256, 25, 5, 0, false⟩, ⟨6209, 6465, 256, 24, 7, 1, false⟩,
   ⟨6465, 6721, 256, 23, 5, 1, false⟩, ⟨6721, 6977, 256, 22, 5, 1, false⟩,
   ⟨6977, 7233, 256, 21, 7, 0, false⟩, ⟨7233, 7489, 256, 20, 5, 0, false⟩,
   ⟨7489, 7745, 256, 19, 5, 0, false⟩, ⟨7745, 8001, 256, 18, 5, 0, false⟩,
   ⟨8001, 8257, 256, 17, 5, 0, false⟩, ⟨8257, 8513, 256, 16, 5, 0, false⟩,
   ⟨8513, 8769, 256, 15, 5, 0, false⟩, ⟨8769, 9025, 256, 14, 4, 0, false⟩,
   ⟨9025, 9281, 256, 13, 4, 0, false⟩, ⟨9281, 9537, 256, 12, 4, 0, false⟩,
   ⟨9537, 9793, 256, 11, 4, 0, false⟩, ⟨9793, 10049, 256, 10, 4, 0, false⟩,
   ⟨10049, 10561, 256, 9, 6, 1, false⟩, ⟨10561, 11073, 256, 7, 5, 0, false⟩,
   ⟨11073, 11585, 256, 5, 5, 0, false⟩, ⟨23170, 23873, 512, 3, 3, 0, false⟩,
   ⟨23873, 24576, 512, 2, 2, 0, false⟩]
def pcp035_od4_s1_boxes : List OddFastBox :=
  pcp035_od4_s1_boxes_c0 ++ pcp035_od4_s1_boxes_c1
private theorem pcp035_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 4 48 1 24576 512
      2977 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 4 48 1 24576 512
      1650 256 (pcp035_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_59 <|
  hr
private theorem pcp035_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 4 48 1 24576 512
      2977 256 pcp035_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od4_s1_118 <|
  checkOddSegFast_nil (by decide)
theorem pcp035_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 4 48 1 24576 512
      1650 256 pcp035_od4_s1_boxes = true :=
  pcp035_od4_s1_ok_s0 <|
  pcp035_od4_s1_ok_last

theorem pcp035_od4_s1 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 4
        1650 256 24576 512) :=
  pcp035_oddSeg 4 1650 256 (by decide) 24576 512 (by decide)
    pcp035_od4_s1_boxes rfl pcp035_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
