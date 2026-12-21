/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od2_s0_0 :
    pcp045_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_1 :
    pcp045_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_2 :
    pcp045_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_3 :
    pcp045_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_4 :
    pcp045_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_5 :
    pcp045_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_6 :
    pcp045_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_7 :
    pcp045_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_8 :
    pcp045_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_9 :
    pcp045_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_10 :
    pcp045_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_11 :
    pcp045_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_12 :
    pcp045_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_13 :
    pcp045_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_14 :
    pcp045_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_15 :
    pcp045_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_16 :
    pcp045_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_17 :
    pcp045_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_18 :
    pcp045_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_19 :
    pcp045_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_20 :
    pcp045_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_21 :
    pcp045_odBoxOk 2
      ⟨241, 242, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_22 :
    pcp045_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_23 :
    pcp045_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_24 :
    pcp045_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_25 :
    pcp045_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_26 :
    pcp045_odBoxOk 2
      ⟨976, 977, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_27 :
    pcp045_odBoxOk 2
      ⟨977, 978, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s0_28 :
    pcp045_odBoxOk 2
      ⟨1956, 1957, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp045_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 12, 1, true⟩,
   ⟨55, 56, 16, 45, 13, 1, true⟩, ⟨112, 113, 32, 45, 13, 1, false⟩,
   ⟨113, 114, 32, 45, 13, 1, false⟩, ⟨114, 115, 32, 45, 14, 1, false⟩,
   ⟨230, 231, 64, 45, 12, 1, false⟩, ⟨231, 232, 64, 45, 12, 1, false⟩,
   ⟨232, 233, 64, 45, 12, 1, false⟩, ⟨233, 234, 64, 45, 12, 1, false⟩,
   ⟨234, 235, 64, 45, 12, 1, false⟩, ⟨235, 236, 64, 45, 13, 1, false⟩,
   ⟨236, 237, 64, 45, 13, 1, false⟩, ⟨237, 238, 64, 45, 13, 1, false⟩,
   ⟨238, 239, 64, 45, 13, 1, false⟩, ⟨239, 240, 64, 45, 14, 1, false⟩,
   ⟨240, 241, 64, 45, 14, 1, false⟩, ⟨241, 242, 64, 45, 15, 1, false⟩,
   ⟨484, 485, 128, 45, 14, 1, false⟩, ⟨485, 486, 128, 45, 14, 1, false⟩,
   ⟨486, 487, 128, 45, 15, 1, false⟩, ⟨487, 488, 128, 45, 15, 1, false⟩,
   ⟨976, 977, 256, 51, 15, 1, false⟩, ⟨977, 978, 256, 51, 16, 1, false⟩,
   ⟨1956, 1957, 512, 51, 17, 1, false⟩]
theorem pcp045_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 1957 512 24 8 pcp045_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od2_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 2
        24 8 1957 512) :=
  pcp045_oddSeg 2 24 8 (by decide) 1957 512 (by decide)
    pcp045_od2_s0_boxes rfl pcp045_od2_s0_ok

theorem pcp045_od2_s1_0 :
    pcp045_odBoxOk 2
      ⟨2789, 2791, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_1 :
    pcp045_odBoxOk 2
      ⟨2791, 2795, 512, 43, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_2 :
    pcp045_odBoxOk 2
      ⟨2795, 2799, 512, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_3 :
    pcp045_odBoxOk 2
      ⟨2799, 2803, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_4 :
    pcp045_odBoxOk 2
      ⟨2803, 2807, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_5 :
    pcp045_odBoxOk 2
      ⟨2807, 2811, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_6 :
    pcp045_odBoxOk 2
      ⟨2811, 2815, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_7 :
    pcp045_odBoxOk 2
      ⟨2815, 2819, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_8 :
    pcp045_odBoxOk 2
      ⟨2819, 2823, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_9 :
    pcp045_odBoxOk 2
      ⟨2823, 2827, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_10 :
    pcp045_odBoxOk 2
      ⟨2827, 2831, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_11 :
    pcp045_odBoxOk 2
      ⟨2831, 2835, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_12 :
    pcp045_odBoxOk 2
      ⟨2835, 2839, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_13 :
    pcp045_odBoxOk 2
      ⟨2839, 2847, 512, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_14 :
    pcp045_odBoxOk 2
      ⟨2847, 2855, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_15 :
    pcp045_odBoxOk 2
      ⟨2855, 2863, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_16 :
    pcp045_odBoxOk 2
      ⟨2863, 2871, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_17 :
    pcp045_odBoxOk 2
      ⟨2871, 2879, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_18 :
    pcp045_odBoxOk 2
      ⟨2879, 2887, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_19 :
    pcp045_odBoxOk 2
      ⟨2887, 2895, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_20 :
    pcp045_odBoxOk 2
      ⟨2895, 2903, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_21 :
    pcp045_odBoxOk 2
      ⟨2903, 2911, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_22 :
    pcp045_odBoxOk 2
      ⟨2911, 2919, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_23 :
    pcp045_odBoxOk 2
      ⟨2919, 2927, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_24 :
    pcp045_odBoxOk 2
      ⟨2927, 2935, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_25 :
    pcp045_odBoxOk 2
      ⟨2935, 2943, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_26 :
    pcp045_odBoxOk 2
      ⟨2943, 2951, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_27 :
    pcp045_odBoxOk 2
      ⟨2951, 2959, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_28 :
    pcp045_odBoxOk 2
      ⟨2959, 2967, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_29 :
    pcp045_odBoxOk 2
      ⟨2967, 2975, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_30 :
    pcp045_odBoxOk 2
      ⟨2975, 2983, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_31 :
    pcp045_odBoxOk 2
      ⟨2983, 2991, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_32 :
    pcp045_odBoxOk 2
      ⟨2991, 2999, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_33 :
    pcp045_odBoxOk 2
      ⟨2999, 3007, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_34 :
    pcp045_odBoxOk 2
      ⟨3007, 3015, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_35 :
    pcp045_odBoxOk 2
      ⟨3015, 3023, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_36 :
    pcp045_odBoxOk 2
      ⟨3023, 3031, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_37 :
    pcp045_odBoxOk 2
      ⟨3031, 3039, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_38 :
    pcp045_odBoxOk 2
      ⟨3039, 3047, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_39 :
    pcp045_odBoxOk 2
      ⟨3047, 3055, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_40 :
    pcp045_odBoxOk 2
      ⟨3055, 3063, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_41 :
    pcp045_odBoxOk 2
      ⟨3063, 3071, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_42 :
    pcp045_odBoxOk 2
      ⟨3071, 3079, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_43 :
    pcp045_odBoxOk 2
      ⟨3079, 3087, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_44 :
    pcp045_odBoxOk 2
      ⟨3087, 3095, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_45 :
    pcp045_odBoxOk 2
      ⟨3095, 3103, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_46 :
    pcp045_odBoxOk 2
      ⟨3103, 3111, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_47 :
    pcp045_odBoxOk 2
      ⟨3111, 3119, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_48 :
    pcp045_odBoxOk 2
      ⟨3119, 3127, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_49 :
    pcp045_odBoxOk 2
      ⟨3127, 3143, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_50 :
    pcp045_odBoxOk 2
      ⟨3143, 3159, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_51 :
    pcp045_odBoxOk 2
      ⟨3159, 3175, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_52 :
    pcp045_odBoxOk 2
      ⟨3175, 3191, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_53 :
    pcp045_odBoxOk 2
      ⟨3191, 3207, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_54 :
    pcp045_odBoxOk 2
      ⟨3207, 3223, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_55 :
    pcp045_odBoxOk 2
      ⟨3223, 3239, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_56 :
    pcp045_odBoxOk 2
      ⟨3239, 3255, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_57 :
    pcp045_odBoxOk 2
      ⟨3255, 3271, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_58 :
    pcp045_odBoxOk 2
      ⟨3271, 3287, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_59 :
    pcp045_odBoxOk 2
      ⟨3287, 3303, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_60 :
    pcp045_odBoxOk 2
      ⟨3303, 3319, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_61 :
    pcp045_odBoxOk 2
      ⟨3319, 3335, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_62 :
    pcp045_odBoxOk 2
      ⟨3335, 3351, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_63 :
    pcp045_odBoxOk 2
      ⟨3351, 3367, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_64 :
    pcp045_odBoxOk 2
      ⟨3367, 3383, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_65 :
    pcp045_odBoxOk 2
      ⟨3383, 3399, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_66 :
    pcp045_odBoxOk 2
      ⟨3399, 3415, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_67 :
    pcp045_odBoxOk 2
      ⟨3415, 3431, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_68 :
    pcp045_odBoxOk 2
      ⟨3431, 3447, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_69 :
    pcp045_odBoxOk 2
      ⟨3447, 3463, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_70 :
    pcp045_odBoxOk 2
      ⟨3463, 3479, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_71 :
    pcp045_odBoxOk 2
      ⟨3479, 3495, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_72 :
    pcp045_odBoxOk 2
      ⟨3495, 3511, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_73 :
    pcp045_odBoxOk 2
      ⟨3511, 3527, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_74 :
    pcp045_odBoxOk 2
      ⟨3527, 3543, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_75 :
    pcp045_odBoxOk 2
      ⟨3543, 3559, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_76 :
    pcp045_odBoxOk 2
      ⟨3559, 3575, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_77 :
    pcp045_odBoxOk 2
      ⟨3575, 3591, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_78 :
    pcp045_odBoxOk 2
      ⟨3591, 3607, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_79 :
    pcp045_odBoxOk 2
      ⟨3607, 3623, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_80 :
    pcp045_odBoxOk 2
      ⟨3623, 3655, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_81 :
    pcp045_odBoxOk 2
      ⟨3655, 3687, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_82 :
    pcp045_odBoxOk 2
      ⟨3687, 3719, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_83 :
    pcp045_odBoxOk 2
      ⟨3719, 3751, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_84 :
    pcp045_odBoxOk 2
      ⟨3751, 3783, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_85 :
    pcp045_odBoxOk 2
      ⟨3783, 3815, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_86 :
    pcp045_odBoxOk 2
      ⟨3815, 3847, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_87 :
    pcp045_odBoxOk 2
      ⟨3847, 3879, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_88 :
    pcp045_odBoxOk 2
      ⟨3879, 3911, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_89 :
    pcp045_odBoxOk 2
      ⟨3911, 3943, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_90 :
    pcp045_odBoxOk 2
      ⟨3943, 3975, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_91 :
    pcp045_odBoxOk 2
      ⟨3975, 4007, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_92 :
    pcp045_odBoxOk 2
      ⟨4007, 4039, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_93 :
    pcp045_odBoxOk 2
      ⟨4039, 4071, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_94 :
    pcp045_odBoxOk 2
      ⟨4071, 4103, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_95 :
    pcp045_odBoxOk 2
      ⟨4103, 4135, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_96 :
    pcp045_odBoxOk 2
      ⟨4135, 4167, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_97 :
    pcp045_odBoxOk 2
      ⟨4167, 4199, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_98 :
    pcp045_odBoxOk 2
      ⟨4199, 4263, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_99 :
    pcp045_odBoxOk 2
      ⟨4263, 4327, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_100 :
    pcp045_odBoxOk 2
      ⟨4327, 4391, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_101 :
    pcp045_odBoxOk 2
      ⟨4391, 4455, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_102 :
    pcp045_odBoxOk 2
      ⟨4455, 4519, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_103 :
    pcp045_odBoxOk 2
      ⟨4519, 4583, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_104 :
    pcp045_odBoxOk 2
      ⟨4583, 4647, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_105 :
    pcp045_odBoxOk 2
      ⟨4647, 4711, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_106 :
    pcp045_odBoxOk 2
      ⟨4711, 4775, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_107 :
    pcp045_odBoxOk 2
      ⟨4775, 4839, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_108 :
    pcp045_odBoxOk 2
      ⟨4839, 4903, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_109 :
    pcp045_odBoxOk 2
      ⟨4903, 4967, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_110 :
    pcp045_odBoxOk 2
      ⟨4967, 5031, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_111 :
    pcp045_odBoxOk 2
      ⟨5031, 5095, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_112 :
    pcp045_odBoxOk 2
      ⟨5095, 5159, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_113 :
    pcp045_odBoxOk 2
      ⟨5159, 5223, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_114 :
    pcp045_odBoxOk 2
      ⟨5223, 5351, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_115 :
    pcp045_odBoxOk 2
      ⟨5351, 5479, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_116 :
    pcp045_odBoxOk 2
      ⟨5479, 5607, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_117 :
    pcp045_odBoxOk 2
      ⟨5607, 5735, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_118 :
    pcp045_odBoxOk 2
      ⟨5735, 5863, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_119 :
    pcp045_odBoxOk 2
      ⟨5863, 5991, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_120 :
    pcp045_odBoxOk 2
      ⟨5991, 6119, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_121 :
    pcp045_odBoxOk 2
      ⟨6119, 6247, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_122 :
    pcp045_odBoxOk 2
      ⟨6247, 6375, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_123 :
    pcp045_odBoxOk 2
      ⟨6375, 6503, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_124 :
    pcp045_odBoxOk 2
      ⟨6503, 6631, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_125 :
    pcp045_odBoxOk 2
      ⟨6631, 6759, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_126 :
    pcp045_odBoxOk 2
      ⟨6759, 6887, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_127 :
    pcp045_odBoxOk 2
      ⟨6887, 7015, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_128 :
    pcp045_odBoxOk 2
      ⟨7015, 7143, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_129 :
    pcp045_odBoxOk 2
      ⟨7143, 7399, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_130 :
    pcp045_odBoxOk 2
      ⟨7399, 7655, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_131 :
    pcp045_odBoxOk 2
      ⟨7655, 7911, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_132 :
    pcp045_odBoxOk 2
      ⟨7911, 8167, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_133 :
    pcp045_odBoxOk 2
      ⟨8167, 8423, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_134 :
    pcp045_odBoxOk 2
      ⟨8423, 8679, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_135 :
    pcp045_odBoxOk 2
      ⟨8679, 8935, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_136 :
    pcp045_odBoxOk 2
      ⟨8935, 9191, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_137 :
    pcp045_odBoxOk 2
      ⟨9191, 9447, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_138 :
    pcp045_odBoxOk 2
      ⟨9447, 9703, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_139 :
    pcp045_odBoxOk 2
      ⟨9703, 9959, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_140 :
    pcp045_odBoxOk 2
      ⟨9959, 10215, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_141 :
    pcp045_odBoxOk 2
      ⟨10215, 10471, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_142 :
    pcp045_odBoxOk 2
      ⟨10471, 10983, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_143 :
    pcp045_odBoxOk 2
      ⟨10983, 11495, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_144 :
    pcp045_odBoxOk 2
      ⟨11495, 12007, 512, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_145 :
    pcp045_odBoxOk 2
      ⟨12007, 12519, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_146 :
    pcp045_odBoxOk 2
      ⟨12519, 13031, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_147 :
    pcp045_odBoxOk 2
      ⟨13031, 13543, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_148 :
    pcp045_odBoxOk 2
      ⟨13543, 14055, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_149 :
    pcp045_odBoxOk 2
      ⟨14055, 14567, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_150 :
    pcp045_odBoxOk 2
      ⟨14567, 15079, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_151 :
    pcp045_odBoxOk 2
      ⟨15079, 15591, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_152 :
    pcp045_odBoxOk 2
      ⟨15591, 16103, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_153 :
    pcp045_odBoxOk 2
      ⟨16103, 16615, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_154 :
    pcp045_odBoxOk 2
      ⟨16615, 17127, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_155 :
    pcp045_odBoxOk 2
      ⟨17127, 18151, 512, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_156 :
    pcp045_odBoxOk 2
      ⟨18151, 19175, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_157 :
    pcp045_odBoxOk 2
      ⟨19175, 20199, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_158 :
    pcp045_odBoxOk 2
      ⟨20199, 21223, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_159 :
    pcp045_odBoxOk 2
      ⟨21223, 22247, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_160 :
    pcp045_odBoxOk 2
      ⟨22247, 23271, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od2_s1_161 :
    pcp045_odBoxOk 2
      ⟨23271, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp045_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2789, 2791, 512, 49, 16, 1, false⟩, ⟨2791, 2795, 512, 43, 17, 2, false⟩,
   ⟨2795, 2799, 512, 43, 17, 1, false⟩, ⟨2799, 2803, 512, 43, 15, 1, false⟩,
   ⟨2803, 2807, 512, 43, 15, 1, false⟩, ⟨2807, 2811, 512, 43, 15, 1, false⟩,
   ⟨2811, 2815, 512, 43, 15, 1, false⟩, ⟨2815, 2819, 512, 43, 14, 1, false⟩,
   ⟨2819, 2823, 512, 43, 14, 1, false⟩, ⟨2823, 2827, 512, 43, 14, 1, false⟩,
   ⟨2827, 2831, 512, 43, 14, 1, false⟩, ⟨2831, 2835, 512, 43, 14, 1, false⟩,
   ⟨2835, 2839, 512, 43, 14, 1, false⟩, ⟨2839, 2847, 512, 43, 17, 1, false⟩,
   ⟨2847, 2855, 512, 43, 15, 1, false⟩, ⟨2855, 2863, 512, 43, 15, 1, false⟩,
   ⟨2863, 2871, 512, 43, 14, 1, false⟩, ⟨2871, 2879, 512, 43, 14, 1, false⟩,
   ⟨2879, 2887, 512, 43, 14, 1, false⟩, ⟨2887, 2895, 512, 43, 14, 1, false⟩,
   ⟨2895, 2903, 512, 43, 13, 1, false⟩, ⟨2903, 2911, 512, 43, 13, 1, false⟩,
   ⟨2911, 2919, 512, 43, 13, 1, false⟩, ⟨2919, 2927, 512, 43, 13, 1, false⟩,
   ⟨2927, 2935, 512, 43, 13, 1, false⟩, ⟨2935, 2943, 512, 43, 13, 1, false⟩,
   ⟨2943, 2951, 512, 43, 13, 1, false⟩, ⟨2951, 2959, 512, 43, 13, 1, false⟩,
   ⟨2959, 2967, 512, 43, 13, 1, false⟩, ⟨2967, 2975, 512, 43, 13, 1, false⟩,
   ⟨2975, 2983, 512, 43, 13, 1, false⟩, ⟨2983, 2991, 512, 43, 13, 1, false⟩,
   ⟨2991, 2999, 512, 43, 13, 1, false⟩, ⟨2999, 3007, 512, 43, 13, 1, false⟩,
   ⟨3007, 3015, 512, 43, 12, 1, false⟩, ⟨3015, 3023, 512, 43, 12, 1, false⟩,
   ⟨3023, 3031, 512, 43, 12, 1, false⟩, ⟨3031, 3039, 512, 43, 12, 1, false⟩,
   ⟨3039, 3047, 512, 43, 12, 1, false⟩, ⟨3047, 3055, 512, 43, 12, 1, false⟩,
   ⟨3055, 3063, 512, 43, 12, 1, false⟩, ⟨3063, 3071, 512, 43, 12, 1, false⟩,
   ⟨3071, 3079, 512, 43, 12, 1, false⟩, ⟨3079, 3087, 512, 42, 12, 1, false⟩,
   ⟨3087, 3095, 512, 42, 12, 1, false⟩, ⟨3095, 3103, 512, 42, 12, 1, false⟩,
   ⟨3103, 3111, 512, 42, 12, 1, false⟩, ⟨3111, 3119, 512, 42, 12, 1, false⟩,
   ⟨3119, 3127, 512, 42, 12, 1, false⟩, ⟨3127, 3143, 512, 42, 15, 1, false⟩,
   ⟨3143, 3159, 512, 42, 14, 1, false⟩, ⟨3159, 3175, 512, 42, 13, 1, false⟩,
   ⟨3175, 3191, 512, 42, 13, 1, false⟩, ⟨3191, 3207, 512, 42, 13, 1, false⟩,
   ⟨3207, 3223, 512, 42, 13, 1, false⟩, ⟨3223, 3239, 512, 42, 13, 1, false⟩,
   ⟨3239, 3255, 512, 42, 12, 1, false⟩, ⟨3255, 3271, 512, 42, 12, 1, false⟩,
   ⟨3271, 3287, 512, 42, 12, 1, false⟩, ⟨3287, 3303, 512, 42, 12, 1, false⟩]
def pcp045_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨3303, 3319, 512, 42, 12, 1, false⟩, ⟨3319, 3335, 512, 42, 11, 1, false⟩,
   ⟨3335, 3351, 512, 42, 11, 1, false⟩, ⟨3351, 3367, 512, 42, 11, 1, false⟩,
   ⟨3367, 3383, 512, 42, 11, 1, false⟩, ⟨3383, 3399, 512, 42, 11, 1, false⟩,
   ⟨3399, 3415, 512, 42, 11, 1, false⟩, ⟨3415, 3431, 512, 42, 11, 1, false⟩,
   ⟨3431, 3447, 512, 42, 11, 1, false⟩, ⟨3447, 3463, 512, 42, 11, 1, false⟩,
   ⟨3463, 3479, 512, 42, 11, 1, false⟩, ⟨3479, 3495, 512, 42, 11, 1, false⟩,
   ⟨3495, 3511, 512, 42, 11, 1, false⟩, ⟨3511, 3527, 512, 42, 10, 1, false⟩,
   ⟨3527, 3543, 512, 42, 10, 1, false⟩, ⟨3543, 3559, 512, 42, 10, 1, false⟩,
   ⟨3559, 3575, 512, 42, 10, 1, false⟩, ⟨3575, 3591, 512, 42, 10, 1, false⟩,
   ⟨3591, 3607, 512, 41, 10, 1, false⟩, ⟨3607, 3623, 512, 41, 10, 1, false⟩,
   ⟨3623, 3655, 512, 41, 12, 1, false⟩, ⟨3655, 3687, 512, 41, 11, 1, false⟩,
   ⟨3687, 3719, 512, 41, 11, 1, false⟩, ⟨3719, 3751, 512, 41, 11, 1, false⟩,
   ⟨3751, 3783, 512, 41, 10, 1, false⟩, ⟨3783, 3815, 512, 41, 10, 1, false⟩,
   ⟨3815, 3847, 512, 41, 10, 1, false⟩, ⟨3847, 3879, 512, 41, 9, 1, false⟩,
   ⟨3879, 3911, 512, 41, 9, 1, false⟩, ⟨3911, 3943, 512, 41, 9, 1, false⟩,
   ⟨3943, 3975, 512, 41, 9, 1, false⟩, ⟨3975, 4007, 512, 41, 9, 1, false⟩,
   ⟨4007, 4039, 512, 41, 9, 1, false⟩, ⟨4039, 4071, 512, 41, 9, 1, false⟩,
   ⟨4071, 4103, 512, 41, 9, 1, false⟩, ⟨4103, 4135, 512, 40, 9, 1, false⟩,
   ⟨4135, 4167, 512, 40, 8, 1, false⟩, ⟨4167, 4199, 512, 40, 8, 1, false⟩,
   ⟨4199, 4263, 512, 40, 11, 1, false⟩, ⟨4263, 4327, 512, 40, 10, 1, false⟩,
   ⟨4327, 4391, 512, 40, 9, 1, false⟩, ⟨4391, 4455, 512, 40, 9, 1, false⟩,
   ⟨4455, 4519, 512, 40, 9, 1, false⟩, ⟨4519, 4583, 512, 40, 8, 1, false⟩,
   ⟨4583, 4647, 512, 40, 8, 1, false⟩, ⟨4647, 4711, 512, 39, 8, 1, false⟩,
   ⟨4711, 4775, 512, 39, 7, 1, false⟩, ⟨4775, 4839, 512, 39, 7, 1, false⟩,
   ⟨4839, 4903, 512, 39, 7, 1, false⟩, ⟨4903, 4967, 512, 39, 7, 1, false⟩,
   ⟨4967, 5031, 512, 39, 7, 1, false⟩, ⟨5031, 5095, 512, 39, 7, 1, false⟩,
   ⟨5095, 5159, 512, 39, 7, 1, false⟩, ⟨5159, 5223, 512, 38, 7, 1, false⟩,
   ⟨5223, 5351, 512, 38, 9, 1, false⟩, ⟨5351, 5479, 512, 38, 8, 1, false⟩,
   ⟨5479, 5607, 512, 38, 7, 1, false⟩, ⟨5607, 5735, 512, 38, 7, 1, false⟩,
   ⟨5735, 5863, 512, 37, 7, 1, false⟩, ⟨5863, 5991, 512, 37, 7, 1, false⟩]
def pcp045_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨5991, 6119, 512, 37, 6, 1, false⟩, ⟨6119, 6247, 512, 37, 6, 1, false⟩,
   ⟨6247, 6375, 512, 36, 6, 1, false⟩, ⟨6375, 6503, 512, 36, 6, 1, false⟩,
   ⟨6503, 6631, 512, 36, 6, 1, false⟩, ⟨6631, 6759, 512, 36, 5, 1, false⟩,
   ⟨6759, 6887, 512, 35, 5, 1, false⟩, ⟨6887, 7015, 512, 35, 5, 1, false⟩,
   ⟨7015, 7143, 512, 35, 5, 1, false⟩, ⟨7143, 7399, 512, 35, 7, 1, false⟩,
   ⟨7399, 7655, 512, 34, 7, 1, false⟩, ⟨7655, 7911, 512, 34, 6, 1, false⟩,
   ⟨7911, 8167, 512, 33, 6, 1, false⟩, ⟨8167, 8423, 512, 33, 6, 1, false⟩,
   ⟨8423, 8679, 512, 32, 5, 1, false⟩, ⟨8679, 8935, 512, 32, 5, 1, false⟩,
   ⟨8935, 9191, 512, 31, 5, 1, false⟩, ⟨9191, 9447, 512, 31, 5, 1, false⟩,
   ⟨9447, 9703, 512, 30, 5, 1, false⟩, ⟨9703, 9959, 512, 30, 6, 0, false⟩,
   ⟨9959, 10215, 512, 29, 5, 0, false⟩, ⟨10215, 10471, 512, 29, 5, 0, false⟩,
   ⟨10471, 10983, 512, 28, 7, 1, false⟩, ⟨10983, 11495, 512, 27, 6, 1, false⟩,
   ⟨11495, 12007, 512, 26, 6, 1, false⟩, ⟨12007, 12519, 512, 25, 6, 0, false⟩,
   ⟨12519, 13031, 512, 24, 5, 0, false⟩, ⟨13031, 13543, 512, 23, 5, 0, false⟩,
   ⟨13543, 14055, 512, 22, 5, 0, false⟩, ⟨14055, 14567, 512, 21, 5, 0, false⟩,
   ⟨14567, 15079, 512, 20, 5, 0, false⟩, ⟨15079, 15591, 512, 19, 5, 0, false⟩,
   ⟨15591, 16103, 512, 18, 4, 0, false⟩, ⟨16103, 16615, 512, 17, 4, 0, false⟩,
   ⟨16615, 17127, 512, 16, 4, 0, false⟩, ⟨17127, 18151, 512, 15, 8, 0, false⟩,
   ⟨18151, 19175, 512, 13, 6, 0, false⟩, ⟨19175, 20199, 512, 11, 6, 0, false⟩,
   ⟨20199, 21223, 512, 9, 5, 0, false⟩, ⟨21223, 22247, 512, 7, 5, 0, false⟩,
   ⟨22247, 23271, 512, 5, 4, 0, false⟩, ⟨23271, 24576, 512, 3, 3, 0, false⟩]
def pcp045_od2_s1_boxes : List OddFastBox :=
  pcp045_od2_s1_boxes_c0 ++ pcp045_od2_s1_boxes_c1 ++ pcp045_od2_s1_boxes_c2
private theorem pcp045_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      3303 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      2789 512 (pcp045_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_59 <|
  hr
private theorem pcp045_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      5991 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      3303 512 (pcp045_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_119 <|
  hr
private theorem pcp045_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      5991 512 pcp045_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od2_s1_161 <|
  checkOddSegFast_nil (by decide)
theorem pcp045_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 2 48 1 24576 512
      2789 512 pcp045_od2_s1_boxes = true :=
  pcp045_od2_s1_ok_s0 <|
  pcp045_od2_s1_ok_s1 <|
  pcp045_od2_s1_ok_last

theorem pcp045_od2_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 2
        2789 512 24576 512) :=
  pcp045_oddSeg 2 2789 512 (by decide) 24576 512 (by decide)
    pcp045_od2_s1_boxes rfl pcp045_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
