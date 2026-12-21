/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP069Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[63/50,1269/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp069_od2_s0_0 :
    pcp069_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_1 :
    pcp069_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_2 :
    pcp069_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_3 :
    pcp069_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_4 :
    pcp069_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_5 :
    pcp069_odBoxOk 2
      ⟨208, 209, 64, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_6 :
    pcp069_odBoxOk 2
      ⟨836, 837, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od2_s0_7 :
    pcp069_odBoxOk 2
      ⟨1674, 1675, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp069_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 12, 1, true⟩, ⟨103, 104, 32, 45, 13, 1, true⟩,
   ⟨208, 209, 64, 45, 13, 4, true⟩, ⟨836, 837, 256, 51, 14, 4, true⟩,
   ⟨1674, 1675, 512, 51, 15, 4, true⟩]
theorem pcp069_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 2 48 1 1675 512 48 16 pcp069_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp069_od2_s0 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 2
        48 16 1675 512) :=
  pcp069_oddSeg 2 48 16 (by decide) 1675 512 (by decide)
    pcp069_od2_s0_boxes rfl pcp069_od2_s0_ok

theorem pcp069_od2_s1_0 :
    pcp069_odBoxOk 2
      ⟨2435, 2437, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_1 :
    pcp069_odBoxOk 2
      ⟨2437, 2441, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_2 :
    pcp069_odBoxOk 2
      ⟨2441, 2449, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_3 :
    pcp069_odBoxOk 2
      ⟨2449, 2465, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_4 :
    pcp069_odBoxOk 2
      ⟨2465, 2481, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_5 :
    pcp069_odBoxOk 2
      ⟨2481, 2497, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_6 :
    pcp069_odBoxOk 2
      ⟨2497, 2513, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_7 :
    pcp069_odBoxOk 2
      ⟨2513, 2529, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_8 :
    pcp069_odBoxOk 2
      ⟨2529, 2561, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_9 :
    pcp069_odBoxOk 2
      ⟨2561, 2593, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_10 :
    pcp069_odBoxOk 2
      ⟨2593, 2625, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_11 :
    pcp069_odBoxOk 2
      ⟨2625, 2657, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_12 :
    pcp069_odBoxOk 2
      ⟨2657, 2689, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_13 :
    pcp069_odBoxOk 2
      ⟨2689, 2721, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_14 :
    pcp069_odBoxOk 2
      ⟨2721, 2753, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_15 :
    pcp069_odBoxOk 2
      ⟨2753, 2785, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_16 :
    pcp069_odBoxOk 2
      ⟨2785, 2849, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_17 :
    pcp069_odBoxOk 2
      ⟨2849, 2913, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_18 :
    pcp069_odBoxOk 2
      ⟨2913, 2977, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_19 :
    pcp069_odBoxOk 2
      ⟨2977, 3041, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_20 :
    pcp069_odBoxOk 2
      ⟨3041, 3105, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_21 :
    pcp069_odBoxOk 2
      ⟨3105, 3169, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_22 :
    pcp069_odBoxOk 2
      ⟨3169, 3233, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_23 :
    pcp069_odBoxOk 2
      ⟨3233, 3297, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_24 :
    pcp069_odBoxOk 2
      ⟨3297, 3361, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_25 :
    pcp069_odBoxOk 2
      ⟨3361, 3425, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_26 :
    pcp069_odBoxOk 2
      ⟨3425, 3553, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_27 :
    pcp069_odBoxOk 2
      ⟨3553, 3681, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_28 :
    pcp069_odBoxOk 2
      ⟨3681, 3809, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_29 :
    pcp069_odBoxOk 2
      ⟨3809, 3937, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_30 :
    pcp069_odBoxOk 2
      ⟨3937, 4065, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_31 :
    pcp069_odBoxOk 2
      ⟨4065, 4193, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_32 :
    pcp069_odBoxOk 2
      ⟨4193, 4321, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_33 :
    pcp069_odBoxOk 2
      ⟨4321, 4449, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_34 :
    pcp069_odBoxOk 2
      ⟨4449, 4577, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_35 :
    pcp069_odBoxOk 2
      ⟨4577, 4705, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_36 :
    pcp069_odBoxOk 2
      ⟨4705, 4833, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_37 :
    pcp069_odBoxOk 2
      ⟨4833, 4961, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_38 :
    pcp069_odBoxOk 2
      ⟨4961, 5217, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_39 :
    pcp069_odBoxOk 2
      ⟨5217, 5473, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_40 :
    pcp069_odBoxOk 2
      ⟨5473, 5729, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_41 :
    pcp069_odBoxOk 2
      ⟨5729, 5985, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_42 :
    pcp069_odBoxOk 2
      ⟨5985, 6241, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_43 :
    pcp069_odBoxOk 2
      ⟨6241, 6497, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_44 :
    pcp069_odBoxOk 2
      ⟨6497, 6753, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_45 :
    pcp069_odBoxOk 2
      ⟨6753, 7009, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_46 :
    pcp069_odBoxOk 2
      ⟨7009, 7265, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_47 :
    pcp069_odBoxOk 2
      ⟨7265, 7521, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_48 :
    pcp069_odBoxOk 2
      ⟨7521, 7777, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_49 :
    pcp069_odBoxOk 2
      ⟨7777, 8289, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_50 :
    pcp069_odBoxOk 2
      ⟨8289, 8801, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_51 :
    pcp069_odBoxOk 2
      ⟨8801, 9313, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_52 :
    pcp069_odBoxOk 2
      ⟨9313, 9825, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_53 :
    pcp069_odBoxOk 2
      ⟨9825, 10337, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_54 :
    pcp069_odBoxOk 2
      ⟨10337, 10849, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_55 :
    pcp069_odBoxOk 2
      ⟨10849, 11361, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_56 :
    pcp069_odBoxOk 2
      ⟨11361, 11873, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_57 :
    pcp069_odBoxOk 2
      ⟨11873, 12897, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_58 :
    pcp069_odBoxOk 2
      ⟨12897, 13921, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_59 :
    pcp069_odBoxOk 2
      ⟨13921, 14945, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_60 :
    pcp069_odBoxOk 2
      ⟨14945, 15969, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_61 :
    pcp069_odBoxOk 2
      ⟨15969, 16993, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_62 :
    pcp069_odBoxOk 2
      ⟨16993, 18017, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_63 :
    pcp069_odBoxOk 2
      ⟨18017, 19041, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_64 :
    pcp069_odBoxOk 2
      ⟨19041, 20065, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_65 :
    pcp069_odBoxOk 2
      ⟨20065, 22113, 512, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_66 :
    pcp069_odBoxOk 2
      ⟨22113, 24161, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od2_s1_67 :
    pcp069_odBoxOk 2
      ⟨24161, 24576, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp069_od2_s1_boxes : List OddFastBox :=
  [⟨2435, 2437, 512, 50, 14, 1, false⟩, ⟨2437, 2441, 512, 44, 13, 1, false⟩,
   ⟨2441, 2449, 512, 44, 13, 1, false⟩, ⟨2449, 2465, 512, 44, 16, 1, false⟩,
   ⟨2465, 2481, 512, 44, 12, 1, false⟩, ⟨2481, 2497, 512, 44, 11, 1, false⟩,
   ⟨2497, 2513, 512, 44, 11, 1, false⟩, ⟨2513, 2529, 512, 44, 11, 1, false⟩,
   ⟨2529, 2561, 512, 44, 12, 1, false⟩, ⟨2561, 2593, 512, 43, 11, 1, false⟩,
   ⟨2593, 2625, 512, 43, 10, 1, false⟩, ⟨2625, 2657, 512, 43, 10, 1, false⟩,
   ⟨2657, 2689, 512, 43, 9, 1, false⟩, ⟨2689, 2721, 512, 43, 9, 1, false⟩,
   ⟨2721, 2753, 512, 43, 9, 1, false⟩, ⟨2753, 2785, 512, 43, 9, 1, false⟩,
   ⟨2785, 2849, 512, 43, 11, 1, false⟩, ⟨2849, 2913, 512, 43, 9, 1, false⟩,
   ⟨2913, 2977, 512, 43, 9, 1, false⟩, ⟨2977, 3041, 512, 43, 8, 1, false⟩,
   ⟨3041, 3105, 512, 43, 8, 1, false⟩, ⟨3105, 3169, 512, 42, 8, 1, false⟩,
   ⟨3169, 3233, 512, 42, 7, 1, false⟩, ⟨3233, 3297, 512, 42, 7, 1, false⟩,
   ⟨3297, 3361, 512, 42, 7, 1, false⟩, ⟨3361, 3425, 512, 42, 7, 1, false⟩,
   ⟨3425, 3553, 512, 42, 9, 1, false⟩, ⟨3553, 3681, 512, 42, 8, 1, false⟩,
   ⟨3681, 3809, 512, 41, 7, 1, false⟩, ⟨3809, 3937, 512, 41, 7, 1, false⟩,
   ⟨3937, 4065, 512, 41, 7, 1, false⟩, ⟨4065, 4193, 512, 41, 7, 1, false⟩,
   ⟨4193, 4321, 512, 40, 6, 1, false⟩, ⟨4321, 4449, 512, 40, 6, 1, false⟩,
   ⟨4449, 4577, 512, 40, 6, 1, false⟩, ⟨4577, 4705, 512, 40, 6, 1, false⟩,
   ⟨4705, 4833, 512, 39, 5, 1, false⟩, ⟨4833, 4961, 512, 39, 5, 1, false⟩,
   ⟨4961, 5217, 512, 39, 8, 1, false⟩, ⟨5217, 5473, 512, 38, 7, 1, false⟩,
   ⟨5473, 5729, 512, 38, 7, 1, false⟩, ⟨5729, 5985, 512, 37, 6, 1, false⟩,
   ⟨5985, 6241, 512, 37, 6, 1, false⟩, ⟨6241, 6497, 512, 36, 5, 1, false⟩,
   ⟨6497, 6753, 512, 36, 5, 1, false⟩, ⟨6753, 7009, 512, 35, 5, 1, false⟩,
   ⟨7009, 7265, 512, 35, 5, 1, false⟩, ⟨7265, 7521, 512, 34, 5, 1, false⟩,
   ⟨7521, 7777, 512, 34, 5, 1, false⟩, ⟨7777, 8289, 512, 33, 7, 1, false⟩,
   ⟨8289, 8801, 512, 32, 6, 1, false⟩, ⟨8801, 9313, 512, 31, 5, 1, false⟩,
   ⟨9313, 9825, 512, 30, 5, 1, false⟩, ⟨9825, 10337, 512, 29, 6, 0, false⟩,
   ⟨10337, 10849, 512, 28, 5, 0, false⟩, ⟨10849, 11361, 512, 27, 5, 0, false⟩,
   ⟨11361, 11873, 512, 26, 5, 0, false⟩, ⟨11873, 12897, 512, 25, 7, 1, false⟩,
   ⟨12897, 13921, 512, 23, 6, 0, false⟩, ⟨13921, 14945, 512, 21, 5, 0, false⟩,
   ⟨14945, 15969, 512, 19, 5, 0, false⟩, ⟨15969, 16993, 512, 17, 5, 0, false⟩,
   ⟨16993, 18017, 512, 15, 5, 0, false⟩, ⟨18017, 19041, 512, 13, 4, 0, false⟩,
   ⟨19041, 20065, 512, 11, 4, 0, false⟩, ⟨20065, 22113, 512, 9, 7, 0, false⟩,
   ⟨22113, 24161, 512, 5, 5, 0, false⟩, ⟨24161, 24576, 512, 1, 1, 0, false⟩]
theorem pcp069_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 2 48 1 24576 512 2435 512 pcp069_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od2_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp069_od2_s1 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 2
        2435 512 24576 512) :=
  pcp069_oddSeg 2 2435 512 (by decide) 24576 512 (by decide)
    pcp069_od2_s1_boxes rfl pcp069_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
