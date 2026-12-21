/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od6_s0_0 :
    pcp045_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_1 :
    pcp045_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_2 :
    pcp045_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_3 :
    pcp045_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_4 :
    pcp045_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_5 :
    pcp045_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_6 :
    pcp045_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_7 :
    pcp045_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_8 :
    pcp045_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_9 :
    pcp045_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_10 :
    pcp045_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_11 :
    pcp045_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_12 :
    pcp045_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_13 :
    pcp045_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_14 :
    pcp045_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_15 :
    pcp045_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_16 :
    pcp045_odBoxOk 6
      ⟨497, 498, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_17 :
    pcp045_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_18 :
    pcp045_odBoxOk 6
      ⟨997, 998, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_19 :
    pcp045_odBoxOk 6
      ⟨998, 999, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s0_20 :
    pcp045_odBoxOk 6
      ⟨1998, 1999, 256, 47, 19, 1, false⟩ = true := by
  decide +kernel
def pcp045_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 12, 4, true⟩, ⟨57, 58, 8, 41, 11, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩,
   ⟨119, 120, 16, 41, 10, 1, true⟩, ⟨240, 241, 32, 41, 9, 1, false⟩,
   ⟨241, 242, 32, 41, 9, 1, false⟩, ⟨242, 243, 32, 41, 10, 1, false⟩,
   ⟨243, 244, 32, 41, 10, 1, false⟩, ⟨244, 245, 32, 41, 10, 1, false⟩,
   ⟨245, 246, 32, 41, 11, 1, false⟩, ⟨246, 247, 32, 41, 11, 1, false⟩,
   ⟨494, 495, 64, 41, 11, 1, false⟩, ⟨495, 496, 64, 41, 11, 1, false⟩,
   ⟨496, 497, 64, 41, 12, 1, false⟩, ⟨497, 498, 64, 41, 13, 1, false⟩,
   ⟨996, 997, 128, 41, 12, 1, false⟩, ⟨997, 998, 128, 41, 13, 1, false⟩,
   ⟨998, 999, 128, 41, 15, 1, false⟩, ⟨1998, 1999, 256, 47, 19, 1, false⟩]
theorem pcp045_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 6 48 1 1999 256 56 8 pcp045_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od6_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 6
        56 8 1999 256) :=
  pcp045_oddSeg 6 56 8 (by decide) 1999 256 (by decide)
    pcp045_od6_s0_boxes rfl pcp045_od6_s0_ok

theorem pcp045_od6_s1_0 :
    pcp045_odBoxOk 6
      ⟨2011, 2013, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_1 :
    pcp045_odBoxOk 6
      ⟨2013, 2017, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_2 :
    pcp045_odBoxOk 6
      ⟨2017, 2021, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_3 :
    pcp045_odBoxOk 6
      ⟨2021, 2025, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_4 :
    pcp045_odBoxOk 6
      ⟨2025, 2033, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_5 :
    pcp045_odBoxOk 6
      ⟨2033, 2041, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_6 :
    pcp045_odBoxOk 6
      ⟨2041, 2049, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_7 :
    pcp045_odBoxOk 6
      ⟨2049, 2057, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_8 :
    pcp045_odBoxOk 6
      ⟨2057, 2065, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_9 :
    pcp045_odBoxOk 6
      ⟨2065, 2081, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_10 :
    pcp045_odBoxOk 6
      ⟨2081, 2097, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_11 :
    pcp045_odBoxOk 6
      ⟨2097, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_12 :
    pcp045_odBoxOk 6
      ⟨2113, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_13 :
    pcp045_odBoxOk 6
      ⟨2129, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_14 :
    pcp045_odBoxOk 6
      ⟨2145, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_15 :
    pcp045_odBoxOk 6
      ⟨2161, 2177, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_16 :
    pcp045_odBoxOk 6
      ⟨2177, 2209, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_17 :
    pcp045_odBoxOk 6
      ⟨2209, 2241, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_18 :
    pcp045_odBoxOk 6
      ⟨2241, 2273, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_19 :
    pcp045_odBoxOk 6
      ⟨2273, 2305, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_20 :
    pcp045_odBoxOk 6
      ⟨2305, 2337, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_21 :
    pcp045_odBoxOk 6
      ⟨2337, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_22 :
    pcp045_odBoxOk 6
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_23 :
    pcp045_odBoxOk 6
      ⟨2401, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_24 :
    pcp045_odBoxOk 6
      ⟨2433, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_25 :
    pcp045_odBoxOk 6
      ⟨2465, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_26 :
    pcp045_odBoxOk 6
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_27 :
    pcp045_odBoxOk 6
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_28 :
    pcp045_odBoxOk 6
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_29 :
    pcp045_odBoxOk 6
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_30 :
    pcp045_odBoxOk 6
      ⟨2625, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_31 :
    pcp045_odBoxOk 6
      ⟨2657, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_32 :
    pcp045_odBoxOk 6
      ⟨2689, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_33 :
    pcp045_odBoxOk 6
      ⟨2721, 2753, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_34 :
    pcp045_odBoxOk 6
      ⟨2753, 2785, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_35 :
    pcp045_odBoxOk 6
      ⟨2785, 2817, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_36 :
    pcp045_odBoxOk 6
      ⟨2817, 2849, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_37 :
    pcp045_odBoxOk 6
      ⟨2849, 2881, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_38 :
    pcp045_odBoxOk 6
      ⟨2881, 2913, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_39 :
    pcp045_odBoxOk 6
      ⟨2913, 2929, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_40 :
    pcp045_odBoxOk 6
      ⟨2929, 2945, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_41 :
    pcp045_odBoxOk 6
      ⟨2945, 2961, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_42 :
    pcp045_odBoxOk 6
      ⟨2961, 2977, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_43 :
    pcp045_odBoxOk 6
      ⟨2977, 2993, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_44 :
    pcp045_odBoxOk 6
      ⟨2993, 3009, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_45 :
    pcp045_odBoxOk 6
      ⟨3009, 3025, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_46 :
    pcp045_odBoxOk 6
      ⟨3025, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_47 :
    pcp045_odBoxOk 6
      ⟨3041, 3057, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_48 :
    pcp045_odBoxOk 6
      ⟨3057, 3073, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_49 :
    pcp045_odBoxOk 6
      ⟨3073, 3089, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_50 :
    pcp045_odBoxOk 6
      ⟨3089, 3105, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_51 :
    pcp045_odBoxOk 6
      ⟨3105, 3121, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_52 :
    pcp045_odBoxOk 6
      ⟨3121, 3137, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_53 :
    pcp045_odBoxOk 6
      ⟨3137, 3153, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_54 :
    pcp045_odBoxOk 6
      ⟨3153, 3169, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_55 :
    pcp045_odBoxOk 6
      ⟨3169, 3185, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_56 :
    pcp045_odBoxOk 6
      ⟨3185, 3201, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_57 :
    pcp045_odBoxOk 6
      ⟨3201, 3217, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_58 :
    pcp045_odBoxOk 6
      ⟨3217, 3249, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_59 :
    pcp045_odBoxOk 6
      ⟨3249, 3281, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_60 :
    pcp045_odBoxOk 6
      ⟨3281, 3313, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_61 :
    pcp045_odBoxOk 6
      ⟨3313, 3345, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_62 :
    pcp045_odBoxOk 6
      ⟨3345, 3377, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_63 :
    pcp045_odBoxOk 6
      ⟨3377, 3409, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_64 :
    pcp045_odBoxOk 6
      ⟨3409, 3441, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_65 :
    pcp045_odBoxOk 6
      ⟨3441, 3473, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_66 :
    pcp045_odBoxOk 6
      ⟨3473, 3537, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_67 :
    pcp045_odBoxOk 6
      ⟨3537, 3601, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_68 :
    pcp045_odBoxOk 6
      ⟨3601, 3665, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_69 :
    pcp045_odBoxOk 6
      ⟨3665, 3729, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_70 :
    pcp045_odBoxOk 6
      ⟨3729, 3793, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_71 :
    pcp045_odBoxOk 6
      ⟨3793, 3857, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_72 :
    pcp045_odBoxOk 6
      ⟨3857, 3921, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_73 :
    pcp045_odBoxOk 6
      ⟨3921, 3985, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_74 :
    pcp045_odBoxOk 6
      ⟨3985, 4049, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_75 :
    pcp045_odBoxOk 6
      ⟨4049, 4177, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_76 :
    pcp045_odBoxOk 6
      ⟨4177, 4305, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_77 :
    pcp045_odBoxOk 6
      ⟨4305, 4433, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_78 :
    pcp045_odBoxOk 6
      ⟨4433, 4561, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_79 :
    pcp045_odBoxOk 6
      ⟨4561, 4689, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_80 :
    pcp045_odBoxOk 6
      ⟨4689, 4817, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_81 :
    pcp045_odBoxOk 6
      ⟨4817, 4945, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_82 :
    pcp045_odBoxOk 6
      ⟨4945, 5073, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_83 :
    pcp045_odBoxOk 6
      ⟨5073, 5201, 256, 29, 13, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_84 :
    pcp045_odBoxOk 6
      ⟨5201, 5329, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_85 :
    pcp045_odBoxOk 6
      ⟨5329, 5585, 256, 28, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_86 :
    pcp045_odBoxOk 6
      ⟨5585, 5841, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_87 :
    pcp045_odBoxOk 6
      ⟨5841, 6097, 256, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_88 :
    pcp045_odBoxOk 6
      ⟨6097, 6353, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_89 :
    pcp045_odBoxOk 6
      ⟨6353, 6609, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_90 :
    pcp045_odBoxOk 6
      ⟨6609, 6865, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_91 :
    pcp045_odBoxOk 6
      ⟨6865, 7121, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_92 :
    pcp045_odBoxOk 6
      ⟨7121, 7377, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_93 :
    pcp045_odBoxOk 6
      ⟨7377, 7633, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_94 :
    pcp045_odBoxOk 6
      ⟨7633, 7889, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_95 :
    pcp045_odBoxOk 6
      ⟨7889, 8145, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_96 :
    pcp045_odBoxOk 6
      ⟨8145, 8401, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_97 :
    pcp045_odBoxOk 6
      ⟨8401, 8913, 256, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_98 :
    pcp045_odBoxOk 6
      ⟨8913, 9425, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_99 :
    pcp045_odBoxOk 6
      ⟨9425, 9937, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_100 :
    pcp045_odBoxOk 6
      ⟨9937, 10449, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_101 :
    pcp045_odBoxOk 6
      ⟨10449, 10961, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_102 :
    pcp045_odBoxOk 6
      ⟨10961, 11473, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_103 :
    pcp045_odBoxOk 6
      ⟨22946, 23761, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od6_s1_104 :
    pcp045_odBoxOk 6
      ⟨23761, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨2011, 2013, 256, 41, 13, 1, false⟩, ⟨2013, 2017, 256, 41, 13, 1, false⟩,
   ⟨2017, 2021, 256, 41, 12, 1, false⟩, ⟨2021, 2025, 256, 41, 11, 1, false⟩,
   ⟨2025, 2033, 256, 41, 13, 1, false⟩, ⟨2033, 2041, 256, 41, 11, 1, false⟩,
   ⟨2041, 2049, 256, 41, 10, 1, false⟩, ⟨2049, 2057, 256, 40, 10, 1, false⟩,
   ⟨2057, 2065, 256, 40, 9, 1, false⟩, ⟨2065, 2081, 256, 40, 11, 1, false⟩,
   ⟨2081, 2097, 256, 40, 10, 1, false⟩, ⟨2097, 2113, 256, 40, 9, 1, false⟩,
   ⟨2113, 2129, 256, 40, 9, 1, false⟩, ⟨2129, 2145, 256, 40, 9, 1, false⟩,
   ⟨2145, 2161, 256, 40, 8, 1, false⟩, ⟨2161, 2177, 256, 40, 8, 1, false⟩,
   ⟨2177, 2209, 256, 40, 11, 1, false⟩, ⟨2209, 2241, 256, 40, 9, 1, false⟩,
   ⟨2241, 2273, 256, 40, 9, 1, false⟩, ⟨2273, 2305, 256, 40, 8, 1, false⟩,
   ⟨2305, 2337, 256, 39, 8, 1, false⟩, ⟨2337, 2369, 256, 39, 8, 1, false⟩,
   ⟨2369, 2401, 256, 39, 8, 1, false⟩, ⟨2401, 2433, 256, 39, 8, 1, false⟩,
   ⟨2433, 2465, 256, 39, 7, 1, false⟩, ⟨2465, 2497, 256, 39, 7, 1, false⟩,
   ⟨2497, 2529, 256, 39, 7, 1, false⟩, ⟨2529, 2561, 256, 39, 7, 1, false⟩,
   ⟨2561, 2593, 256, 38, 7, 1, false⟩, ⟨2593, 2625, 256, 38, 7, 1, false⟩,
   ⟨2625, 2657, 256, 38, 7, 1, false⟩, ⟨2657, 2689, 256, 38, 7, 1, false⟩,
   ⟨2689, 2721, 256, 38, 7, 1, false⟩, ⟨2721, 2753, 256, 38, 8, 1, false⟩,
   ⟨2753, 2785, 256, 38, 8, 1, false⟩, ⟨2785, 2817, 256, 38, 8, 1, false⟩,
   ⟨2817, 2849, 256, 37, 8, 1, false⟩, ⟨2849, 2881, 256, 37, 9, 1, false⟩,
   ⟨2881, 2913, 256, 37, 10, 1, false⟩, ⟨2913, 2929, 256, 37, 7, 1, false⟩,
   ⟨2929, 2945, 256, 37, 8, 1, false⟩, ⟨2945, 2961, 256, 37, 8, 1, false⟩,
   ⟨2961, 2977, 256, 37, 8, 1, false⟩, ⟨2977, 2993, 256, 37, 8, 1, false⟩,
   ⟨2993, 3009, 256, 37, 8, 1, false⟩, ⟨3009, 3025, 256, 37, 8, 1, false⟩,
   ⟨3025, 3041, 256, 37, 9, 1, false⟩, ⟨3041, 3057, 256, 37, 9, 1, false⟩,
   ⟨3057, 3073, 256, 37, 9, 1, false⟩, ⟨3073, 3089, 256, 36, 9, 1, false⟩,
   ⟨3089, 3105, 256, 36, 9, 1, false⟩, ⟨3105, 3121, 256, 36, 9, 1, false⟩,
   ⟨3121, 3137, 256, 36, 8, 1, false⟩, ⟨3137, 3153, 256, 36, 8, 1, false⟩,
   ⟨3153, 3169, 256, 36, 8, 1, false⟩, ⟨3169, 3185, 256, 36, 8, 1, false⟩,
   ⟨3185, 3201, 256, 36, 7, 1, false⟩, ⟨3201, 3217, 256, 36, 7, 1, false⟩,
   ⟨3217, 3249, 256, 36, 9, 1, false⟩, ⟨3249, 3281, 256, 36, 8, 1, false⟩]
def pcp045_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨3281, 3313, 256, 36, 8, 1, false⟩, ⟨3313, 3345, 256, 36, 7, 1, false⟩,
   ⟨3345, 3377, 256, 35, 7, 1, false⟩, ⟨3377, 3409, 256, 35, 7, 1, false⟩,
   ⟨3409, 3441, 256, 35, 6, 1, false⟩, ⟨3441, 3473, 256, 35, 6, 1, false⟩,
   ⟨3473, 3537, 256, 35, 9, 1, false⟩, ⟨3537, 3601, 256, 35, 7, 1, false⟩,
   ⟨3601, 3665, 256, 34, 7, 1, false⟩, ⟨3665, 3729, 256, 34, 6, 1, false⟩,
   ⟨3729, 3793, 256, 34, 6, 1, false⟩, ⟨3793, 3857, 256, 34, 6, 1, false⟩,
   ⟨3857, 3921, 256, 33, 6, 1, false⟩, ⟨3921, 3985, 256, 33, 5, 1, false⟩,
   ⟨3985, 4049, 256, 33, 5, 1, false⟩, ⟨4049, 4177, 256, 33, 8, 1, false⟩,
   ⟨4177, 4305, 256, 32, 7, 1, false⟩, ⟨4305, 4433, 256, 32, 6, 1, false⟩,
   ⟨4433, 4561, 256, 31, 6, 1, false⟩, ⟨4561, 4689, 256, 31, 5, 1, false⟩,
   ⟨4689, 4817, 256, 30, 5, 1, false⟩, ⟨4817, 4945, 256, 30, 5, 1, false⟩,
   ⟨4945, 5073, 256, 29, 5, 1, false⟩, ⟨5073, 5201, 256, 29, 13, 0, false⟩,
   ⟨5201, 5329, 256, 28, 6, 0, false⟩, ⟨5329, 5585, 256, 28, 9, 1, false⟩,
   ⟨5585, 5841, 256, 27, 6, 1, false⟩, ⟨5841, 6097, 256, 26, 6, 1, false⟩,
   ⟨6097, 6353, 256, 25, 6, 0, false⟩, ⟨6353, 6609, 256, 24, 5, 0, false⟩,
   ⟨6609, 6865, 256, 23, 5, 0, false⟩, ⟨6865, 7121, 256, 22, 5, 0, false⟩,
   ⟨7121, 7377, 256, 21, 5, 0, false⟩, ⟨7377, 7633, 256, 20, 5, 0, false⟩,
   ⟨7633, 7889, 256, 19, 5, 0, false⟩, ⟨7889, 8145, 256, 18, 4, 0, false⟩,
   ⟨8145, 8401, 256, 17, 4, 0, false⟩, ⟨8401, 8913, 256, 16, 7, 1, false⟩,
   ⟨8913, 9425, 256, 14, 6, 0, false⟩, ⟨9425, 9937, 256, 12, 6, 0, false⟩,
   ⟨9937, 10449, 256, 10, 5, 0, false⟩, ⟨10449, 10961, 256, 8, 5, 0, false⟩,
   ⟨10961, 11473, 256, 6, 5, 0, false⟩, ⟨22946, 23761, 512, 4, 4, 0, false⟩,
   ⟨23761, 24576, 512, 2, 2, 0, false⟩]
def pcp045_od6_s1_boxes : List OddFastBox :=
  pcp045_od6_s1_boxes_c0 ++ pcp045_od6_s1_boxes_c1
private theorem pcp045_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 6 48 1 24576 512
      3281 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 6 48 1 24576 512
      2011 256 (pcp045_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_59 <|
  hr
private theorem pcp045_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 6 48 1 24576 512
      3281 256 pcp045_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od6_s1_104 <|
  checkOddSegFast_nil (by decide)
theorem pcp045_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 6 48 1 24576 512
      2011 256 pcp045_od6_s1_boxes = true :=
  pcp045_od6_s1_ok_s0 <|
  pcp045_od6_s1_ok_last

theorem pcp045_od6_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 6
        2011 256 24576 512) :=
  pcp045_oddSeg 6 2011 256 (by decide) 24576 512 (by decide)
    pcp045_od6_s1_boxes rfl pcp045_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
