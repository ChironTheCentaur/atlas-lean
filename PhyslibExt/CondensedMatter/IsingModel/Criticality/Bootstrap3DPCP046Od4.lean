/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od4_s0_0 :
    pcp046_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_1 :
    pcp046_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_2 :
    pcp046_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_3 :
    pcp046_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_4 :
    pcp046_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_5 :
    pcp046_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_6 :
    pcp046_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_7 :
    pcp046_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_8 :
    pcp046_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_9 :
    pcp046_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_10 :
    pcp046_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_11 :
    pcp046_odBoxOk 4
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_12 :
    pcp046_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_13 :
    pcp046_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_14 :
    pcp046_odBoxOk 4
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_15 :
    pcp046_odBoxOk 4
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_16 :
    pcp046_odBoxOk 4
      ⟨372, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_17 :
    pcp046_odBoxOk 4
      ⟨373, 374, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_18 :
    pcp046_odBoxOk 4
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_19 :
    pcp046_odBoxOk 4
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_20 :
    pcp046_odBoxOk 4
      ⟨376, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_21 :
    pcp046_odBoxOk 4
      ⟨377, 378, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_22 :
    pcp046_odBoxOk 4
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_23 :
    pcp046_odBoxOk 4
      ⟨757, 758, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_24 :
    pcp046_odBoxOk 4
      ⟨758, 759, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_25 :
    pcp046_odBoxOk 4
      ⟨759, 760, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_26 :
    pcp046_odBoxOk 4
      ⟨1520, 1521, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_27 :
    pcp046_odBoxOk 4
      ⟨3042, 3043, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_28 :
    pcp046_odBoxOk 4
      ⟨6086, 6087, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s0_29 :
    pcp046_odBoxOk 4
      ⟨6087, 6088, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp046_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩,
   ⟨85, 86, 16, 43, 9, 1, true⟩, ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 178, 32, 43, 10, 1, false⟩,
   ⟨178, 179, 32, 43, 10, 1, false⟩, ⟨179, 180, 32, 43, 11, 1, false⟩,
   ⟨180, 181, 32, 43, 11, 1, false⟩, ⟨181, 182, 32, 43, 11, 1, false⟩,
   ⟨182, 183, 32, 43, 11, 1, false⟩, ⟨183, 184, 32, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 12, 1, false⟩, ⟨185, 186, 32, 43, 13, 1, false⟩,
   ⟨372, 373, 64, 43, 11, 1, false⟩, ⟨373, 374, 64, 43, 11, 1, false⟩,
   ⟨374, 375, 64, 43, 12, 1, false⟩, ⟨375, 376, 64, 43, 12, 1, false⟩,
   ⟨376, 377, 64, 43, 13, 1, false⟩, ⟨377, 378, 64, 43, 13, 1, false⟩,
   ⟨756, 757, 128, 43, 13, 1, false⟩, ⟨757, 758, 128, 43, 13, 1, false⟩,
   ⟨758, 759, 128, 43, 13, 1, false⟩, ⟨759, 760, 128, 43, 14, 1, false⟩,
   ⟨1520, 1521, 256, 49, 15, 1, false⟩, ⟨3042, 3043, 512, 49, 15, 1, false⟩,
   ⟨6086, 6087, 1024, 49, 16, 1, false⟩, ⟨6087, 6088, 1024, 49, 18, 2, false⟩]
theorem pcp046_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 6088 1024 40 8 pcp046_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od4_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 4
        40 8 6088 1024) :=
  pcp046_oddSeg 4 40 8 (by decide) 6088 1024 (by decide)
    pcp046_od4_s0_boxes rfl pcp046_od4_s0_ok

theorem pcp046_od4_s1_0 :
    pcp046_odBoxOk 4
      ⟨3164, 3165, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_1 :
    pcp046_odBoxOk 4
      ⟨3165, 3167, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_2 :
    pcp046_odBoxOk 4
      ⟨3167, 3171, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_3 :
    pcp046_odBoxOk 4
      ⟨3171, 3175, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_4 :
    pcp046_odBoxOk 4
      ⟨3175, 3179, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_5 :
    pcp046_odBoxOk 4
      ⟨3179, 3183, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_6 :
    pcp046_odBoxOk 4
      ⟨3183, 3191, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_7 :
    pcp046_odBoxOk 4
      ⟨3191, 3199, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_8 :
    pcp046_odBoxOk 4
      ⟨3199, 3207, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_9 :
    pcp046_odBoxOk 4
      ⟨3207, 3215, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_10 :
    pcp046_odBoxOk 4
      ⟨3215, 3223, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_11 :
    pcp046_odBoxOk 4
      ⟨3223, 3231, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_12 :
    pcp046_odBoxOk 4
      ⟨3231, 3239, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_13 :
    pcp046_odBoxOk 4
      ⟨3239, 3247, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_14 :
    pcp046_odBoxOk 4
      ⟨3247, 3255, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_15 :
    pcp046_odBoxOk 4
      ⟨3255, 3263, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_16 :
    pcp046_odBoxOk 4
      ⟨3263, 3271, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_17 :
    pcp046_odBoxOk 4
      ⟨3271, 3279, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_18 :
    pcp046_odBoxOk 4
      ⟨3279, 3287, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_19 :
    pcp046_odBoxOk 4
      ⟨3287, 3295, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_20 :
    pcp046_odBoxOk 4
      ⟨3295, 3303, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_21 :
    pcp046_odBoxOk 4
      ⟨3303, 3311, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_22 :
    pcp046_odBoxOk 4
      ⟨3311, 3319, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_23 :
    pcp046_odBoxOk 4
      ⟨3319, 3327, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_24 :
    pcp046_odBoxOk 4
      ⟨3327, 3343, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_25 :
    pcp046_odBoxOk 4
      ⟨3343, 3359, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_26 :
    pcp046_odBoxOk 4
      ⟨3359, 3375, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_27 :
    pcp046_odBoxOk 4
      ⟨3375, 3391, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_28 :
    pcp046_odBoxOk 4
      ⟨3391, 3407, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_29 :
    pcp046_odBoxOk 4
      ⟨3407, 3423, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_30 :
    pcp046_odBoxOk 4
      ⟨3423, 3439, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_31 :
    pcp046_odBoxOk 4
      ⟨3439, 3455, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_32 :
    pcp046_odBoxOk 4
      ⟨3455, 3471, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_33 :
    pcp046_odBoxOk 4
      ⟨3471, 3487, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_34 :
    pcp046_odBoxOk 4
      ⟨3487, 3503, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_35 :
    pcp046_odBoxOk 4
      ⟨3503, 3519, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_36 :
    pcp046_odBoxOk 4
      ⟨3519, 3535, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_37 :
    pcp046_odBoxOk 4
      ⟨3535, 3551, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_38 :
    pcp046_odBoxOk 4
      ⟨3551, 3567, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_39 :
    pcp046_odBoxOk 4
      ⟨3567, 3583, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_40 :
    pcp046_odBoxOk 4
      ⟨3583, 3599, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_41 :
    pcp046_odBoxOk 4
      ⟨3599, 3615, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_42 :
    pcp046_odBoxOk 4
      ⟨3615, 3631, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_43 :
    pcp046_odBoxOk 4
      ⟨3631, 3647, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_44 :
    pcp046_odBoxOk 4
      ⟨3647, 3663, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_45 :
    pcp046_odBoxOk 4
      ⟨3663, 3679, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_46 :
    pcp046_odBoxOk 4
      ⟨3679, 3695, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_47 :
    pcp046_odBoxOk 4
      ⟨3695, 3711, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_48 :
    pcp046_odBoxOk 4
      ⟨3711, 3727, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_49 :
    pcp046_odBoxOk 4
      ⟨3727, 3743, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_50 :
    pcp046_odBoxOk 4
      ⟨3743, 3759, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_51 :
    pcp046_odBoxOk 4
      ⟨3759, 3775, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_52 :
    pcp046_odBoxOk 4
      ⟨3775, 3791, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_53 :
    pcp046_odBoxOk 4
      ⟨3791, 3807, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_54 :
    pcp046_odBoxOk 4
      ⟨3807, 3823, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_55 :
    pcp046_odBoxOk 4
      ⟨3823, 3839, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_56 :
    pcp046_odBoxOk 4
      ⟨3839, 3855, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_57 :
    pcp046_odBoxOk 4
      ⟨3855, 3871, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_58 :
    pcp046_odBoxOk 4
      ⟨3871, 3887, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_59 :
    pcp046_odBoxOk 4
      ⟨3887, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_60 :
    pcp046_odBoxOk 4
      ⟨3903, 3919, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_61 :
    pcp046_odBoxOk 4
      ⟨3919, 3935, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_62 :
    pcp046_odBoxOk 4
      ⟨3935, 3951, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_63 :
    pcp046_odBoxOk 4
      ⟨3951, 3967, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_64 :
    pcp046_odBoxOk 4
      ⟨3967, 3983, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_65 :
    pcp046_odBoxOk 4
      ⟨3983, 4015, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_66 :
    pcp046_odBoxOk 4
      ⟨4015, 4047, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_67 :
    pcp046_odBoxOk 4
      ⟨4047, 4079, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_68 :
    pcp046_odBoxOk 4
      ⟨4079, 4111, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_69 :
    pcp046_odBoxOk 4
      ⟨4111, 4143, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_70 :
    pcp046_odBoxOk 4
      ⟨4143, 4175, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_71 :
    pcp046_odBoxOk 4
      ⟨4175, 4207, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_72 :
    pcp046_odBoxOk 4
      ⟨4207, 4239, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_73 :
    pcp046_odBoxOk 4
      ⟨4239, 4271, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_74 :
    pcp046_odBoxOk 4
      ⟨4271, 4303, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_75 :
    pcp046_odBoxOk 4
      ⟨4303, 4335, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_76 :
    pcp046_odBoxOk 4
      ⟨4335, 4367, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_77 :
    pcp046_odBoxOk 4
      ⟨4367, 4399, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_78 :
    pcp046_odBoxOk 4
      ⟨4399, 4431, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_79 :
    pcp046_odBoxOk 4
      ⟨4431, 4463, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_80 :
    pcp046_odBoxOk 4
      ⟨4463, 4527, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_81 :
    pcp046_odBoxOk 4
      ⟨4527, 4591, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_82 :
    pcp046_odBoxOk 4
      ⟨4591, 4655, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_83 :
    pcp046_odBoxOk 4
      ⟨4655, 4719, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_84 :
    pcp046_odBoxOk 4
      ⟨4719, 4783, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_85 :
    pcp046_odBoxOk 4
      ⟨4783, 4847, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_86 :
    pcp046_odBoxOk 4
      ⟨4847, 4911, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_87 :
    pcp046_odBoxOk 4
      ⟨4911, 4975, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_88 :
    pcp046_odBoxOk 4
      ⟨4975, 5039, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_89 :
    pcp046_odBoxOk 4
      ⟨5039, 5103, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_90 :
    pcp046_odBoxOk 4
      ⟨5103, 5167, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_91 :
    pcp046_odBoxOk 4
      ⟨5167, 5231, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_92 :
    pcp046_odBoxOk 4
      ⟨5231, 5295, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_93 :
    pcp046_odBoxOk 4
      ⟨5295, 5423, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_94 :
    pcp046_odBoxOk 4
      ⟨5423, 5551, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_95 :
    pcp046_odBoxOk 4
      ⟨5551, 5679, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_96 :
    pcp046_odBoxOk 4
      ⟨5679, 5807, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_97 :
    pcp046_odBoxOk 4
      ⟨5807, 5935, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_98 :
    pcp046_odBoxOk 4
      ⟨5935, 6063, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_99 :
    pcp046_odBoxOk 4
      ⟨6063, 6191, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_100 :
    pcp046_odBoxOk 4
      ⟨6191, 6319, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_101 :
    pcp046_odBoxOk 4
      ⟨6319, 6447, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_102 :
    pcp046_odBoxOk 4
      ⟨6447, 6575, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_103 :
    pcp046_odBoxOk 4
      ⟨6575, 6703, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_104 :
    pcp046_odBoxOk 4
      ⟨6703, 6959, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_105 :
    pcp046_odBoxOk 4
      ⟨6959, 7215, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_106 :
    pcp046_odBoxOk 4
      ⟨7215, 7471, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_107 :
    pcp046_odBoxOk 4
      ⟨7471, 7727, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_108 :
    pcp046_odBoxOk 4
      ⟨7727, 7983, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_109 :
    pcp046_odBoxOk 4
      ⟨7983, 8239, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_110 :
    pcp046_odBoxOk 4
      ⟨8239, 8495, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_111 :
    pcp046_odBoxOk 4
      ⟨8495, 8751, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_112 :
    pcp046_odBoxOk 4
      ⟨8751, 9007, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_113 :
    pcp046_odBoxOk 4
      ⟨9007, 9263, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_114 :
    pcp046_odBoxOk 4
      ⟨9263, 9519, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_115 :
    pcp046_odBoxOk 4
      ⟨9519, 10031, 512, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_116 :
    pcp046_odBoxOk 4
      ⟨10031, 10543, 512, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_117 :
    pcp046_odBoxOk 4
      ⟨10543, 11055, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_118 :
    pcp046_odBoxOk 4
      ⟨11055, 11567, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_119 :
    pcp046_odBoxOk 4
      ⟨11567, 12079, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_120 :
    pcp046_odBoxOk 4
      ⟨12079, 12591, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_121 :
    pcp046_odBoxOk 4
      ⟨12591, 13103, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_122 :
    pcp046_odBoxOk 4
      ⟨13103, 13615, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_123 :
    pcp046_odBoxOk 4
      ⟨13615, 14127, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_124 :
    pcp046_odBoxOk 4
      ⟨14127, 14639, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_125 :
    pcp046_odBoxOk 4
      ⟨14639, 15663, 512, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_126 :
    pcp046_odBoxOk 4
      ⟨15663, 16687, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_127 :
    pcp046_odBoxOk 4
      ⟨16687, 17711, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_128 :
    pcp046_odBoxOk 4
      ⟨17711, 18735, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_129 :
    pcp046_odBoxOk 4
      ⟨18735, 19759, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_130 :
    pcp046_odBoxOk 4
      ⟨19759, 20783, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_131 :
    pcp046_odBoxOk 4
      ⟨20783, 21807, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_132 :
    pcp046_odBoxOk 4
      ⟨21807, 22831, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od4_s1_133 :
    pcp046_odBoxOk 4
      ⟨22831, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp046_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3164, 3165, 512, 48, 14, 1, false⟩, ⟨3165, 3167, 512, 48, 14, 1, false⟩,
   ⟨3167, 3171, 512, 42, 14, 1, false⟩, ⟨3171, 3175, 512, 42, 13, 1, false⟩,
   ⟨3175, 3179, 512, 42, 13, 1, false⟩, ⟨3179, 3183, 512, 42, 13, 1, false⟩,
   ⟨3183, 3191, 512, 42, 15, 1, false⟩, ⟨3191, 3199, 512, 42, 13, 1, false⟩,
   ⟨3199, 3207, 512, 42, 13, 1, false⟩, ⟨3207, 3215, 512, 42, 13, 1, false⟩,
   ⟨3215, 3223, 512, 42, 12, 1, false⟩, ⟨3223, 3231, 512, 42, 12, 1, false⟩,
   ⟨3231, 3239, 512, 42, 12, 1, false⟩, ⟨3239, 3247, 512, 42, 12, 1, false⟩,
   ⟨3247, 3255, 512, 42, 11, 1, false⟩, ⟨3255, 3263, 512, 42, 11, 1, false⟩,
   ⟨3263, 3271, 512, 42, 11, 1, false⟩, ⟨3271, 3279, 512, 42, 11, 1, false⟩,
   ⟨3279, 3287, 512, 42, 11, 1, false⟩, ⟨3287, 3295, 512, 42, 11, 1, false⟩,
   ⟨3295, 3303, 512, 42, 11, 1, false⟩, ⟨3303, 3311, 512, 42, 11, 1, false⟩,
   ⟨3311, 3319, 512, 42, 11, 1, false⟩, ⟨3319, 3327, 512, 42, 11, 1, false⟩,
   ⟨3327, 3343, 512, 42, 14, 1, false⟩, ⟨3343, 3359, 512, 42, 13, 1, false⟩,
   ⟨3359, 3375, 512, 42, 13, 1, false⟩, ⟨3375, 3391, 512, 42, 13, 1, false⟩,
   ⟨3391, 3407, 512, 42, 12, 1, false⟩, ⟨3407, 3423, 512, 42, 12, 1, false⟩,
   ⟨3423, 3439, 512, 42, 12, 1, false⟩, ⟨3439, 3455, 512, 42, 12, 1, false⟩,
   ⟨3455, 3471, 512, 42, 12, 1, false⟩, ⟨3471, 3487, 512, 42, 12, 1, false⟩,
   ⟨3487, 3503, 512, 42, 12, 1, false⟩, ⟨3503, 3519, 512, 42, 12, 1, false⟩,
   ⟨3519, 3535, 512, 42, 12, 1, false⟩, ⟨3535, 3551, 512, 42, 11, 1, false⟩,
   ⟨3551, 3567, 512, 42, 11, 1, false⟩, ⟨3567, 3583, 512, 42, 11, 1, false⟩,
   ⟨3583, 3599, 512, 42, 11, 1, false⟩, ⟨3599, 3615, 512, 41, 11, 1, false⟩,
   ⟨3615, 3631, 512, 41, 11, 1, false⟩, ⟨3631, 3647, 512, 41, 11, 1, false⟩,
   ⟨3647, 3663, 512, 41, 11, 1, false⟩, ⟨3663, 3679, 512, 41, 11, 1, false⟩,
   ⟨3679, 3695, 512, 41, 11, 1, false⟩, ⟨3695, 3711, 512, 41, 11, 1, false⟩,
   ⟨3711, 3727, 512, 41, 11, 1, false⟩, ⟨3727, 3743, 512, 41, 11, 1, false⟩,
   ⟨3743, 3759, 512, 41, 11, 1, false⟩, ⟨3759, 3775, 512, 41, 11, 1, false⟩,
   ⟨3775, 3791, 512, 41, 10, 1, false⟩, ⟨3791, 3807, 512, 41, 10, 1, false⟩,
   ⟨3807, 3823, 512, 41, 10, 1, false⟩, ⟨3823, 3839, 512, 41, 10, 1, false⟩,
   ⟨3839, 3855, 512, 41, 10, 1, false⟩, ⟨3855, 3871, 512, 41, 9, 1, false⟩,
   ⟨3871, 3887, 512, 41, 9, 1, false⟩, ⟨3887, 3903, 512, 41, 9, 1, false⟩]
def pcp046_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨3903, 3919, 512, 41, 9, 1, false⟩, ⟨3919, 3935, 512, 41, 9, 1, false⟩,
   ⟨3935, 3951, 512, 41, 9, 1, false⟩, ⟨3951, 3967, 512, 41, 9, 1, false⟩,
   ⟨3967, 3983, 512, 41, 9, 1, false⟩, ⟨3983, 4015, 512, 41, 11, 1, false⟩,
   ⟨4015, 4047, 512, 41, 11, 1, false⟩, ⟨4047, 4079, 512, 41, 10, 1, false⟩,
   ⟨4079, 4111, 512, 41, 9, 1, false⟩, ⟨4111, 4143, 512, 40, 9, 1, false⟩,
   ⟨4143, 4175, 512, 40, 9, 1, false⟩, ⟨4175, 4207, 512, 40, 9, 1, false⟩,
   ⟨4207, 4239, 512, 40, 9, 1, false⟩, ⟨4239, 4271, 512, 40, 9, 1, false⟩,
   ⟨4271, 4303, 512, 40, 8, 1, false⟩, ⟨4303, 4335, 512, 40, 8, 1, false⟩,
   ⟨4335, 4367, 512, 40, 8, 1, false⟩, ⟨4367, 4399, 512, 40, 7, 1, false⟩,
   ⟨4399, 4431, 512, 40, 7, 1, false⟩, ⟨4431, 4463, 512, 40, 7, 1, false⟩,
   ⟨4463, 4527, 512, 40, 11, 1, false⟩, ⟨4527, 4591, 512, 40, 9, 1, false⟩,
   ⟨4591, 4655, 512, 40, 9, 1, false⟩, ⟨4655, 4719, 512, 39, 8, 1, false⟩,
   ⟨4719, 4783, 512, 39, 7, 1, false⟩, ⟨4783, 4847, 512, 39, 7, 1, false⟩,
   ⟨4847, 4911, 512, 39, 7, 1, false⟩, ⟨4911, 4975, 512, 39, 7, 1, false⟩,
   ⟨4975, 5039, 512, 39, 7, 1, false⟩, ⟨5039, 5103, 512, 39, 7, 1, false⟩,
   ⟨5103, 5167, 512, 39, 7, 1, false⟩, ⟨5167, 5231, 512, 38, 7, 1, false⟩,
   ⟨5231, 5295, 512, 38, 6, 1, false⟩, ⟨5295, 5423, 512, 38, 9, 1, false⟩,
   ⟨5423, 5551, 512, 38, 7, 1, false⟩, ⟨5551, 5679, 512, 38, 7, 1, false⟩,
   ⟨5679, 5807, 512, 37, 7, 1, false⟩, ⟨5807, 5935, 512, 37, 6, 1, false⟩,
   ⟨5935, 6063, 512, 37, 6, 1, false⟩, ⟨6063, 6191, 512, 37, 5, 1, false⟩,
   ⟨6191, 6319, 512, 36, 5, 1, false⟩, ⟨6319, 6447, 512, 36, 5, 1, false⟩,
   ⟨6447, 6575, 512, 36, 5, 1, false⟩, ⟨6575, 6703, 512, 36, 5, 1, false⟩,
   ⟨6703, 6959, 512, 35, 9, 1, false⟩, ⟨6959, 7215, 512, 35, 7, 1, false⟩,
   ⟨7215, 7471, 512, 34, 6, 1, false⟩, ⟨7471, 7727, 512, 34, 5, 1, false⟩,
   ⟨7727, 7983, 512, 33, 5, 1, false⟩, ⟨7983, 8239, 512, 33, 5, 1, false⟩,
   ⟨8239, 8495, 512, 32, 6, 0, false⟩, ⟨8495, 8751, 512, 32, 5, 0, false⟩,
   ⟨8751, 9007, 512, 31, 5, 0, false⟩, ⟨9007, 9263, 512, 31, 5, 0, false⟩,
   ⟨9263, 9519, 512, 30, 5, 0, false⟩, ⟨9519, 10031, 512, 30, 7, 1, false⟩,
   ⟨10031, 10543, 512, 29, 7, 0, false⟩, ⟨10543, 11055, 512, 28, 5, 0, false⟩,
   ⟨11055, 11567, 512, 27, 5, 0, false⟩, ⟨11567, 12079, 512, 26, 5, 0, false⟩]
def pcp046_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨12079, 12591, 512, 25, 5, 0, false⟩, ⟨12591, 13103, 512, 24, 4, 0, false⟩,
   ⟨13103, 13615, 512, 23, 4, 0, false⟩, ⟨13615, 14127, 512, 22, 4, 0, false⟩,
   ⟨14127, 14639, 512, 21, 4, 0, false⟩, ⟨14639, 15663, 512, 20, 7, 1, false⟩,
   ⟨15663, 16687, 512, 18, 6, 0, false⟩, ⟨16687, 17711, 512, 16, 5, 0, false⟩,
   ⟨17711, 18735, 512, 14, 5, 0, false⟩, ⟨18735, 19759, 512, 12, 5, 0, false⟩,
   ⟨19759, 20783, 512, 10, 4, 0, false⟩, ⟨20783, 21807, 512, 8, 4, 0, false⟩,
   ⟨21807, 22831, 512, 6, 4, 0, false⟩, ⟨22831, 24576, 512, 4, 4, 0, false⟩]
def pcp046_od4_s1_boxes : List OddFastBox :=
  pcp046_od4_s1_boxes_c0 ++ pcp046_od4_s1_boxes_c1 ++ pcp046_od4_s1_boxes_c2
private theorem pcp046_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      3903 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      3164 512 (pcp046_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_59 <|
  hr
private theorem pcp046_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      12079 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      3903 512 (pcp046_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_119 <|
  hr
private theorem pcp046_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      12079 512 pcp046_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od4_s1_133 <|
  checkOddSegFast_nil (by decide)
theorem pcp046_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 4 48 1 24576 512
      3164 512 pcp046_od4_s1_boxes = true :=
  pcp046_od4_s1_ok_s0 <|
  pcp046_od4_s1_ok_s1 <|
  pcp046_od4_s1_ok_last

theorem pcp046_od4_s1 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 4
        3164 512 24576 512) :=
  pcp046_oddSeg 4 3164 512 (by decide) 24576 512 (by decide)
    pcp046_od4_s1_boxes rfl pcp046_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
