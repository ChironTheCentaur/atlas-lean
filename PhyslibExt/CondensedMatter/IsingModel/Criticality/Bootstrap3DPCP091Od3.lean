/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP091Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[1281/1000,2571/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp091_od3_s0_0 :
    pcp091_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_1 :
    pcp091_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_2 :
    pcp091_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_3 :
    pcp091_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_4 :
    pcp091_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_5 :
    pcp091_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_6 :
    pcp091_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_7 :
    pcp091_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_8 :
    pcp091_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_9 :
    pcp091_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_10 :
    pcp091_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_11 :
    pcp091_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_12 :
    pcp091_odBoxOk 3
      ⟨281, 282, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_13 :
    pcp091_odBoxOk 3
      ⟨282, 283, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_14 :
    pcp091_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp091_od3_s0_15 :
    pcp091_odBoxOk 3
      ⟨2268, 2269, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp091_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 13, 4, true⟩, ⟨65, 66, 16, 44, 14, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 13, 1, true⟩,
   ⟨137, 138, 32, 44, 14, 1, true⟩, ⟨138, 139, 32, 44, 15, 1, true⟩,
   ⟨278, 279, 64, 44, 13, 1, true⟩, ⟨279, 280, 64, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 14, 1, true⟩, ⟨281, 282, 64, 44, 16, 1, true⟩,
   ⟨282, 283, 64, 44, 16, 5, true⟩, ⟨566, 567, 128, 44, 16, 5, true⟩,
   ⟨2268, 2269, 512, 50, 18, 5, true⟩]
theorem pcp091_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 2269 512 64 16 pcp091_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od3_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 3
        64 16 2269 512) :=
  pcp091_oddSeg 3 64 16 (by decide) 2269 512 (by decide)
    pcp091_od3_s0_boxes rfl pcp091_od3_s0_ok

theorem pcp091_od3_s1_0 :
    pcp091_odBoxOk 3
      ⟨2445, 2447, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_1 :
    pcp091_odBoxOk 3
      ⟨2447, 2451, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_2 :
    pcp091_odBoxOk 3
      ⟨2451, 2455, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_3 :
    pcp091_odBoxOk 3
      ⟨2455, 2463, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_4 :
    pcp091_odBoxOk 3
      ⟨2463, 2471, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_5 :
    pcp091_odBoxOk 3
      ⟨2471, 2479, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_6 :
    pcp091_odBoxOk 3
      ⟨2479, 2487, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_7 :
    pcp091_odBoxOk 3
      ⟨2487, 2495, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_8 :
    pcp091_odBoxOk 3
      ⟨2495, 2503, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_9 :
    pcp091_odBoxOk 3
      ⟨2503, 2511, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_10 :
    pcp091_odBoxOk 3
      ⟨2511, 2527, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_11 :
    pcp091_odBoxOk 3
      ⟨2527, 2543, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_12 :
    pcp091_odBoxOk 3
      ⟨2543, 2559, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_13 :
    pcp091_odBoxOk 3
      ⟨2559, 2575, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_14 :
    pcp091_odBoxOk 3
      ⟨2575, 2591, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_15 :
    pcp091_odBoxOk 3
      ⟨2591, 2607, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_16 :
    pcp091_odBoxOk 3
      ⟨2607, 2623, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_17 :
    pcp091_odBoxOk 3
      ⟨2623, 2639, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_18 :
    pcp091_odBoxOk 3
      ⟨2639, 2655, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_19 :
    pcp091_odBoxOk 3
      ⟨2655, 2671, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_20 :
    pcp091_odBoxOk 3
      ⟨2671, 2687, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_21 :
    pcp091_odBoxOk 3
      ⟨2687, 2703, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_22 :
    pcp091_odBoxOk 3
      ⟨2703, 2719, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_23 :
    pcp091_odBoxOk 3
      ⟨2719, 2735, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_24 :
    pcp091_odBoxOk 3
      ⟨2735, 2751, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_25 :
    pcp091_odBoxOk 3
      ⟨2751, 2767, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_26 :
    pcp091_odBoxOk 3
      ⟨2767, 2783, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_27 :
    pcp091_odBoxOk 3
      ⟨2783, 2799, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_28 :
    pcp091_odBoxOk 3
      ⟨2799, 2831, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_29 :
    pcp091_odBoxOk 3
      ⟨2831, 2863, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_30 :
    pcp091_odBoxOk 3
      ⟨2863, 2895, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_31 :
    pcp091_odBoxOk 3
      ⟨2895, 2927, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_32 :
    pcp091_odBoxOk 3
      ⟨2927, 2959, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_33 :
    pcp091_odBoxOk 3
      ⟨2959, 2991, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_34 :
    pcp091_odBoxOk 3
      ⟨2991, 3023, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_35 :
    pcp091_odBoxOk 3
      ⟨3023, 3055, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_36 :
    pcp091_odBoxOk 3
      ⟨3055, 3087, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_37 :
    pcp091_odBoxOk 3
      ⟨3087, 3119, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_38 :
    pcp091_odBoxOk 3
      ⟨3119, 3151, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_39 :
    pcp091_odBoxOk 3
      ⟨3151, 3183, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_40 :
    pcp091_odBoxOk 3
      ⟨3183, 3215, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_41 :
    pcp091_odBoxOk 3
      ⟨3215, 3247, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_42 :
    pcp091_odBoxOk 3
      ⟨3247, 3279, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_43 :
    pcp091_odBoxOk 3
      ⟨3279, 3311, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_44 :
    pcp091_odBoxOk 3
      ⟨3311, 3343, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_45 :
    pcp091_odBoxOk 3
      ⟨3343, 3375, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_46 :
    pcp091_odBoxOk 3
      ⟨3375, 3407, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_47 :
    pcp091_odBoxOk 3
      ⟨3407, 3439, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_48 :
    pcp091_odBoxOk 3
      ⟨3439, 3471, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_49 :
    pcp091_odBoxOk 3
      ⟨3471, 3503, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_50 :
    pcp091_odBoxOk 3
      ⟨3503, 3535, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_51 :
    pcp091_odBoxOk 3
      ⟨3535, 3567, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_52 :
    pcp091_odBoxOk 3
      ⟨3567, 3599, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_53 :
    pcp091_odBoxOk 3
      ⟨3599, 3631, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_54 :
    pcp091_odBoxOk 3
      ⟨3631, 3663, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_55 :
    pcp091_odBoxOk 3
      ⟨3663, 3695, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_56 :
    pcp091_odBoxOk 3
      ⟨3695, 3727, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_57 :
    pcp091_odBoxOk 3
      ⟨3727, 3759, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_58 :
    pcp091_odBoxOk 3
      ⟨3759, 3791, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_59 :
    pcp091_odBoxOk 3
      ⟨3791, 3823, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_60 :
    pcp091_odBoxOk 3
      ⟨3823, 3855, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_61 :
    pcp091_odBoxOk 3
      ⟨3855, 3887, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_62 :
    pcp091_odBoxOk 3
      ⟨3887, 3919, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_63 :
    pcp091_odBoxOk 3
      ⟨3919, 3951, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_64 :
    pcp091_odBoxOk 3
      ⟨3951, 3983, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_65 :
    pcp091_odBoxOk 3
      ⟨3983, 4015, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_66 :
    pcp091_odBoxOk 3
      ⟨4015, 4047, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_67 :
    pcp091_odBoxOk 3
      ⟨4047, 4079, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_68 :
    pcp091_odBoxOk 3
      ⟨4079, 4111, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_69 :
    pcp091_odBoxOk 3
      ⟨4111, 4143, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_70 :
    pcp091_odBoxOk 3
      ⟨4143, 4175, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_71 :
    pcp091_odBoxOk 3
      ⟨4175, 4207, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_72 :
    pcp091_odBoxOk 3
      ⟨4207, 4271, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_73 :
    pcp091_odBoxOk 3
      ⟨4271, 4335, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_74 :
    pcp091_odBoxOk 3
      ⟨4335, 4399, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_75 :
    pcp091_odBoxOk 3
      ⟨4399, 4463, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_76 :
    pcp091_odBoxOk 3
      ⟨4463, 4527, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_77 :
    pcp091_odBoxOk 3
      ⟨4527, 4591, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_78 :
    pcp091_odBoxOk 3
      ⟨4591, 4655, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_79 :
    pcp091_odBoxOk 3
      ⟨4655, 4719, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_80 :
    pcp091_odBoxOk 3
      ⟨4719, 4783, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_81 :
    pcp091_odBoxOk 3
      ⟨4783, 4847, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_82 :
    pcp091_odBoxOk 3
      ⟨4847, 4911, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_83 :
    pcp091_odBoxOk 3
      ⟨4911, 4975, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_84 :
    pcp091_odBoxOk 3
      ⟨4975, 5039, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_85 :
    pcp091_odBoxOk 3
      ⟨5039, 5103, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_86 :
    pcp091_odBoxOk 3
      ⟨5103, 5167, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_87 :
    pcp091_odBoxOk 3
      ⟨5167, 5231, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_88 :
    pcp091_odBoxOk 3
      ⟨5231, 5295, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_89 :
    pcp091_odBoxOk 3
      ⟨5295, 5423, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_90 :
    pcp091_odBoxOk 3
      ⟨5423, 5551, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_91 :
    pcp091_odBoxOk 3
      ⟨5551, 5679, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_92 :
    pcp091_odBoxOk 3
      ⟨5679, 5807, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_93 :
    pcp091_odBoxOk 3
      ⟨5807, 5935, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_94 :
    pcp091_odBoxOk 3
      ⟨5935, 6063, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_95 :
    pcp091_odBoxOk 3
      ⟨6063, 6191, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_96 :
    pcp091_odBoxOk 3
      ⟨6191, 6319, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_97 :
    pcp091_odBoxOk 3
      ⟨6319, 6447, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_98 :
    pcp091_odBoxOk 3
      ⟨6447, 6575, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_99 :
    pcp091_odBoxOk 3
      ⟨6575, 6703, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_100 :
    pcp091_odBoxOk 3
      ⟨6703, 6831, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_101 :
    pcp091_odBoxOk 3
      ⟨6831, 6959, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_102 :
    pcp091_odBoxOk 3
      ⟨6959, 7087, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_103 :
    pcp091_odBoxOk 3
      ⟨7087, 7343, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_104 :
    pcp091_odBoxOk 3
      ⟨7343, 7599, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_105 :
    pcp091_odBoxOk 3
      ⟨7599, 7855, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_106 :
    pcp091_odBoxOk 3
      ⟨7855, 8111, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_107 :
    pcp091_odBoxOk 3
      ⟨8111, 8367, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_108 :
    pcp091_odBoxOk 3
      ⟨8367, 8623, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_109 :
    pcp091_odBoxOk 3
      ⟨8623, 8879, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_110 :
    pcp091_odBoxOk 3
      ⟨8879, 9135, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_111 :
    pcp091_odBoxOk 3
      ⟨9135, 9391, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_112 :
    pcp091_odBoxOk 3
      ⟨9391, 9647, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_113 :
    pcp091_odBoxOk 3
      ⟨9647, 9903, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_114 :
    pcp091_odBoxOk 3
      ⟨9903, 10159, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_115 :
    pcp091_odBoxOk 3
      ⟨10159, 10415, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_116 :
    pcp091_odBoxOk 3
      ⟨10415, 10671, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_117 :
    pcp091_odBoxOk 3
      ⟨10671, 11183, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_118 :
    pcp091_odBoxOk 3
      ⟨11183, 11695, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_119 :
    pcp091_odBoxOk 3
      ⟨11695, 12207, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_120 :
    pcp091_odBoxOk 3
      ⟨12207, 12719, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_121 :
    pcp091_odBoxOk 3
      ⟨12719, 13231, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_122 :
    pcp091_odBoxOk 3
      ⟨13231, 13743, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_123 :
    pcp091_odBoxOk 3
      ⟨13743, 14255, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_124 :
    pcp091_odBoxOk 3
      ⟨14255, 14767, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_125 :
    pcp091_odBoxOk 3
      ⟨14767, 15279, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_126 :
    pcp091_odBoxOk 3
      ⟨15279, 15791, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_127 :
    pcp091_odBoxOk 3
      ⟨15791, 16303, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_128 :
    pcp091_odBoxOk 3
      ⟨16303, 16815, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_129 :
    pcp091_odBoxOk 3
      ⟨16815, 17327, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_130 :
    pcp091_odBoxOk 3
      ⟨17327, 18351, 512, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_131 :
    pcp091_odBoxOk 3
      ⟨18351, 19375, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_132 :
    pcp091_odBoxOk 3
      ⟨19375, 20399, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_133 :
    pcp091_odBoxOk 3
      ⟨20399, 21423, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_134 :
    pcp091_odBoxOk 3
      ⟨21423, 22447, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_135 :
    pcp091_odBoxOk 3
      ⟨22447, 23471, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od3_s1_136 :
    pcp091_odBoxOk 3
      ⟨23471, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2445, 2447, 512, 50, 15, 1, false⟩, ⟨2447, 2451, 512, 44, 15, 1, false⟩,
   ⟨2451, 2455, 512, 44, 14, 1, false⟩, ⟨2455, 2463, 512, 44, 17, 1, false⟩,
   ⟨2463, 2471, 512, 44, 14, 1, false⟩, ⟨2471, 2479, 512, 44, 13, 1, false⟩,
   ⟨2479, 2487, 512, 44, 13, 1, false⟩, ⟨2487, 2495, 512, 44, 12, 1, false⟩,
   ⟨2495, 2503, 512, 44, 12, 1, false⟩, ⟨2503, 2511, 512, 44, 12, 1, false⟩,
   ⟨2511, 2527, 512, 44, 15, 1, false⟩, ⟨2527, 2543, 512, 44, 13, 1, false⟩,
   ⟨2543, 2559, 512, 44, 12, 1, false⟩, ⟨2559, 2575, 512, 44, 12, 1, false⟩,
   ⟨2575, 2591, 512, 43, 12, 1, false⟩, ⟨2591, 2607, 512, 43, 12, 1, false⟩,
   ⟨2607, 2623, 512, 43, 11, 1, false⟩, ⟨2623, 2639, 512, 43, 11, 1, false⟩,
   ⟨2639, 2655, 512, 43, 11, 1, false⟩, ⟨2655, 2671, 512, 43, 11, 1, false⟩,
   ⟨2671, 2687, 512, 43, 11, 1, false⟩, ⟨2687, 2703, 512, 43, 11, 1, false⟩,
   ⟨2703, 2719, 512, 43, 10, 1, false⟩, ⟨2719, 2735, 512, 43, 10, 1, false⟩,
   ⟨2735, 2751, 512, 43, 10, 1, false⟩, ⟨2751, 2767, 512, 43, 10, 1, false⟩,
   ⟨2767, 2783, 512, 43, 10, 1, false⟩, ⟨2783, 2799, 512, 43, 10, 1, false⟩,
   ⟨2799, 2831, 512, 43, 13, 1, false⟩, ⟨2831, 2863, 512, 43, 12, 1, false⟩,
   ⟨2863, 2895, 512, 43, 12, 1, false⟩, ⟨2895, 2927, 512, 43, 11, 1, false⟩,
   ⟨2927, 2959, 512, 43, 11, 1, false⟩, ⟨2959, 2991, 512, 43, 11, 1, false⟩,
   ⟨2991, 3023, 512, 43, 11, 1, false⟩, ⟨3023, 3055, 512, 43, 11, 1, false⟩,
   ⟨3055, 3087, 512, 43, 11, 1, false⟩, ⟨3087, 3119, 512, 42, 11, 1, false⟩,
   ⟨3119, 3151, 512, 42, 10, 1, false⟩, ⟨3151, 3183, 512, 42, 10, 1, false⟩,
   ⟨3183, 3215, 512, 42, 10, 1, false⟩, ⟨3215, 3247, 512, 42, 10, 1, false⟩,
   ⟨3247, 3279, 512, 42, 10, 1, false⟩, ⟨3279, 3311, 512, 42, 10, 1, false⟩,
   ⟨3311, 3343, 512, 42, 10, 1, false⟩, ⟨3343, 3375, 512, 42, 10, 1, false⟩,
   ⟨3375, 3407, 512, 42, 10, 1, false⟩, ⟨3407, 3439, 512, 42, 10, 1, false⟩,
   ⟨3439, 3471, 512, 42, 10, 1, false⟩, ⟨3471, 3503, 512, 42, 10, 1, false⟩,
   ⟨3503, 3535, 512, 42, 10, 1, false⟩, ⟨3535, 3567, 512, 42, 9, 1, false⟩,
   ⟨3567, 3599, 512, 42, 9, 1, false⟩, ⟨3599, 3631, 512, 41, 9, 1, false⟩,
   ⟨3631, 3663, 512, 41, 9, 1, false⟩, ⟨3663, 3695, 512, 41, 9, 1, false⟩,
   ⟨3695, 3727, 512, 41, 9, 1, false⟩, ⟨3727, 3759, 512, 41, 9, 1, false⟩,
   ⟨3759, 3791, 512, 41, 9, 1, false⟩, ⟨3791, 3823, 512, 41, 9, 1, false⟩]
def pcp091_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨3823, 3855, 512, 41, 9, 1, false⟩, ⟨3855, 3887, 512, 41, 9, 1, false⟩,
   ⟨3887, 3919, 512, 41, 8, 1, false⟩, ⟨3919, 3951, 512, 41, 8, 1, false⟩,
   ⟨3951, 3983, 512, 41, 8, 1, false⟩, ⟨3983, 4015, 512, 41, 8, 1, false⟩,
   ⟨4015, 4047, 512, 41, 8, 1, false⟩, ⟨4047, 4079, 512, 41, 8, 1, false⟩,
   ⟨4079, 4111, 512, 41, 8, 1, false⟩, ⟨4111, 4143, 512, 40, 8, 1, false⟩,
   ⟨4143, 4175, 512, 40, 7, 1, false⟩, ⟨4175, 4207, 512, 40, 7, 1, false⟩,
   ⟨4207, 4271, 512, 40, 10, 1, false⟩, ⟨4271, 4335, 512, 40, 9, 1, false⟩,
   ⟨4335, 4399, 512, 40, 9, 1, false⟩, ⟨4399, 4463, 512, 40, 8, 1, false⟩,
   ⟨4463, 4527, 512, 40, 8, 1, false⟩, ⟨4527, 4591, 512, 40, 8, 1, false⟩,
   ⟨4591, 4655, 512, 40, 7, 1, false⟩, ⟨4655, 4719, 512, 39, 7, 1, false⟩,
   ⟨4719, 4783, 512, 39, 7, 1, false⟩, ⟨4783, 4847, 512, 39, 7, 1, false⟩,
   ⟨4847, 4911, 512, 39, 7, 1, false⟩, ⟨4911, 4975, 512, 39, 7, 1, false⟩,
   ⟨4975, 5039, 512, 39, 7, 1, false⟩, ⟨5039, 5103, 512, 39, 6, 1, false⟩,
   ⟨5103, 5167, 512, 39, 6, 1, false⟩, ⟨5167, 5231, 512, 38, 6, 1, false⟩,
   ⟨5231, 5295, 512, 38, 6, 1, false⟩, ⟨5295, 5423, 512, 38, 9, 1, false⟩,
   ⟨5423, 5551, 512, 38, 7, 1, false⟩, ⟨5551, 5679, 512, 38, 7, 1, false⟩,
   ⟨5679, 5807, 512, 37, 7, 1, false⟩, ⟨5807, 5935, 512, 37, 6, 1, false⟩,
   ⟨5935, 6063, 512, 37, 6, 1, false⟩, ⟨6063, 6191, 512, 37, 6, 1, false⟩,
   ⟨6191, 6319, 512, 36, 6, 1, false⟩, ⟨6319, 6447, 512, 36, 5, 1, false⟩,
   ⟨6447, 6575, 512, 36, 5, 1, false⟩, ⟨6575, 6703, 512, 36, 5, 1, false⟩,
   ⟨6703, 6831, 512, 35, 5, 1, false⟩, ⟨6831, 6959, 512, 35, 5, 1, false⟩,
   ⟨6959, 7087, 512, 35, 5, 1, false⟩, ⟨7087, 7343, 512, 35, 9, 1, false⟩,
   ⟨7343, 7599, 512, 34, 7, 1, false⟩, ⟨7599, 7855, 512, 34, 6, 1, false⟩,
   ⟨7855, 8111, 512, 33, 6, 1, false⟩, ⟨8111, 8367, 512, 33, 5, 1, false⟩,
   ⟨8367, 8623, 512, 32, 5, 1, false⟩, ⟨8623, 8879, 512, 32, 5, 1, false⟩,
   ⟨8879, 9135, 512, 31, 7, 0, false⟩, ⟨9135, 9391, 512, 31, 6, 0, false⟩,
   ⟨9391, 9647, 512, 30, 5, 0, false⟩, ⟨9647, 9903, 512, 30, 5, 0, false⟩,
   ⟨9903, 10159, 512, 29, 5, 0, false⟩, ⟨10159, 10415, 512, 29, 5, 0, false⟩,
   ⟨10415, 10671, 512, 28, 5, 0, false⟩, ⟨10671, 11183, 512, 28, 7, 1, false⟩,
   ⟨11183, 11695, 512, 27, 6, 1, false⟩, ⟨11695, 12207, 512, 26, 6, 0, false⟩]
def pcp091_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨12207, 12719, 512, 25, 5, 0, false⟩, ⟨12719, 13231, 512, 24, 5, 0, false⟩,
   ⟨13231, 13743, 512, 23, 5, 0, false⟩, ⟨13743, 14255, 512, 22, 5, 0, false⟩,
   ⟨14255, 14767, 512, 21, 4, 0, false⟩, ⟨14767, 15279, 512, 20, 4, 0, false⟩,
   ⟨15279, 15791, 512, 19, 4, 0, false⟩, ⟨15791, 16303, 512, 18, 4, 0, false⟩,
   ⟨16303, 16815, 512, 17, 4, 0, false⟩, ⟨16815, 17327, 512, 16, 4, 0, false⟩,
   ⟨17327, 18351, 512, 15, 6, 1, false⟩, ⟨18351, 19375, 512, 13, 6, 0, false⟩,
   ⟨19375, 20399, 512, 11, 5, 0, false⟩, ⟨20399, 21423, 512, 9, 5, 0, false⟩,
   ⟨21423, 22447, 512, 7, 5, 0, false⟩, ⟨22447, 23471, 512, 5, 4, 0, false⟩,
   ⟨23471, 24576, 512, 3, 3, 0, false⟩]
def pcp091_od3_s1_boxes : List OddFastBox :=
  pcp091_od3_s1_boxes_c0 ++ pcp091_od3_s1_boxes_c1 ++ pcp091_od3_s1_boxes_c2
private theorem pcp091_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      3823 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      2445 512 (pcp091_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_59 <|
  hr
private theorem pcp091_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      12207 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      3823 512 (pcp091_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_119 <|
  hr
private theorem pcp091_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      12207 512 pcp091_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od3_s1_136 <|
  checkOddSegFast_nil (by decide)
theorem pcp091_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 3 48 1 24576 512
      2445 512 pcp091_od3_s1_boxes = true :=
  pcp091_od3_s1_ok_s0 <|
  pcp091_od3_s1_ok_s1 <|
  pcp091_od3_s1_ok_last

theorem pcp091_od3_s1 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 3
        2445 512 24576 512) :=
  pcp091_oddSeg 3 2445 512 (by decide) 24576 512 (by decide)
    pcp091_od3_s1_boxes rfl pcp091_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
