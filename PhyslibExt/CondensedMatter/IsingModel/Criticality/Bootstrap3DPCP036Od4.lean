/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP036Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[176/125,141/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp036_od4_s0_0 :
    pcp036_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_1 :
    pcp036_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_2 :
    pcp036_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_3 :
    pcp036_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_4 :
    pcp036_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_5 :
    pcp036_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_6 :
    pcp036_odBoxOk 4
      ⟨87, 88, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_7 :
    pcp036_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_8 :
    pcp036_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_9 :
    pcp036_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_10 :
    pcp036_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_11 :
    pcp036_odBoxOk 4
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_12 :
    pcp036_odBoxOk 4
      ⟨181, 182, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_13 :
    pcp036_odBoxOk 4
      ⟨182, 183, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_14 :
    pcp036_odBoxOk 4
      ⟨366, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_15 :
    pcp036_odBoxOk 4
      ⟨367, 368, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_16 :
    pcp036_odBoxOk 4
      ⟨368, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_17 :
    pcp036_odBoxOk 4
      ⟨369, 370, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_18 :
    pcp036_odBoxOk 4
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_19 :
    pcp036_odBoxOk 4
      ⟨371, 372, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_20 :
    pcp036_odBoxOk 4
      ⟨372, 373, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_21 :
    pcp036_odBoxOk 4
      ⟨746, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_22 :
    pcp036_odBoxOk 4
      ⟨747, 748, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_23 :
    pcp036_odBoxOk 4
      ⟨748, 749, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_24 :
    pcp036_odBoxOk 4
      ⟨749, 750, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_25 :
    pcp036_odBoxOk 4
      ⟨750, 751, 128, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_26 :
    pcp036_odBoxOk 4
      ⟨1502, 1503, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s0_27 :
    pcp036_odBoxOk 4
      ⟨3006, 3007, 512, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp036_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩, ⟨83, 84, 16, 43, 9, 1, true⟩,
   ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩, ⟨86, 87, 16, 43, 11, 1, true⟩,
   ⟨87, 88, 16, 43, 12, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 12, 1, false⟩,
   ⟨181, 182, 32, 43, 13, 1, false⟩, ⟨182, 183, 32, 43, 14, 1, false⟩,
   ⟨366, 367, 64, 43, 11, 1, false⟩, ⟨367, 368, 64, 43, 12, 1, false⟩,
   ⟨368, 369, 64, 43, 12, 1, false⟩, ⟨369, 370, 64, 43, 12, 1, false⟩,
   ⟨370, 371, 64, 43, 13, 1, false⟩, ⟨371, 372, 64, 43, 13, 1, false⟩,
   ⟨372, 373, 64, 43, 14, 1, false⟩, ⟨746, 747, 128, 43, 13, 1, false⟩,
   ⟨747, 748, 128, 43, 13, 1, false⟩, ⟨748, 749, 128, 43, 14, 1, false⟩,
   ⟨749, 750, 128, 43, 14, 1, false⟩, ⟨750, 751, 128, 43, 17, 1, false⟩,
   ⟨1502, 1503, 256, 49, 16, 1, false⟩, ⟨3006, 3007, 512, 49, 18, 2, false⟩]
theorem pcp036_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 4 48 1 3007 512 40 8 pcp036_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od4_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 4
        40 8 3007 512) :=
  pcp036_oddSeg 4 40 8 (by decide) 3007 512 (by decide)
    pcp036_od4_s0_boxes rfl pcp036_od4_s0_ok

theorem pcp036_od4_s1_0 :
    pcp036_odBoxOk 4
      ⟨3247, 3249, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_1 :
    pcp036_odBoxOk 4
      ⟨3249, 3251, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_2 :
    pcp036_odBoxOk 4
      ⟨3251, 3255, 512, 42, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_3 :
    pcp036_odBoxOk 4
      ⟨3255, 3259, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_4 :
    pcp036_odBoxOk 4
      ⟨3259, 3263, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_5 :
    pcp036_odBoxOk 4
      ⟨3263, 3267, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_6 :
    pcp036_odBoxOk 4
      ⟨3267, 3271, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_7 :
    pcp036_odBoxOk 4
      ⟨3271, 3275, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_8 :
    pcp036_odBoxOk 4
      ⟨3275, 3279, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_9 :
    pcp036_odBoxOk 4
      ⟨3279, 3283, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_10 :
    pcp036_odBoxOk 4
      ⟨3283, 3287, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_11 :
    pcp036_odBoxOk 4
      ⟨3287, 3291, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_12 :
    pcp036_odBoxOk 4
      ⟨3291, 3295, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_13 :
    pcp036_odBoxOk 4
      ⟨3295, 3299, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_14 :
    pcp036_odBoxOk 4
      ⟨3299, 3303, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_15 :
    pcp036_odBoxOk 4
      ⟨3303, 3307, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_16 :
    pcp036_odBoxOk 4
      ⟨3307, 3311, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_17 :
    pcp036_odBoxOk 4
      ⟨3311, 3315, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_18 :
    pcp036_odBoxOk 4
      ⟨3315, 3319, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_19 :
    pcp036_odBoxOk 4
      ⟨3319, 3327, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_20 :
    pcp036_odBoxOk 4
      ⟨3327, 3335, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_21 :
    pcp036_odBoxOk 4
      ⟨3335, 3343, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_22 :
    pcp036_odBoxOk 4
      ⟨3343, 3351, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_23 :
    pcp036_odBoxOk 4
      ⟨3351, 3359, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_24 :
    pcp036_odBoxOk 4
      ⟨3359, 3367, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_25 :
    pcp036_odBoxOk 4
      ⟨3367, 3375, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_26 :
    pcp036_odBoxOk 4
      ⟨3375, 3383, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_27 :
    pcp036_odBoxOk 4
      ⟨3383, 3391, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_28 :
    pcp036_odBoxOk 4
      ⟨3391, 3399, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_29 :
    pcp036_odBoxOk 4
      ⟨3399, 3407, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_30 :
    pcp036_odBoxOk 4
      ⟨3407, 3415, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_31 :
    pcp036_odBoxOk 4
      ⟨3415, 3423, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_32 :
    pcp036_odBoxOk 4
      ⟨3423, 3431, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_33 :
    pcp036_odBoxOk 4
      ⟨3431, 3439, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_34 :
    pcp036_odBoxOk 4
      ⟨3439, 3447, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_35 :
    pcp036_odBoxOk 4
      ⟨3447, 3455, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_36 :
    pcp036_odBoxOk 4
      ⟨3455, 3463, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_37 :
    pcp036_odBoxOk 4
      ⟨3463, 3471, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_38 :
    pcp036_odBoxOk 4
      ⟨3471, 3487, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_39 :
    pcp036_odBoxOk 4
      ⟨3487, 3503, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_40 :
    pcp036_odBoxOk 4
      ⟨3503, 3519, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_41 :
    pcp036_odBoxOk 4
      ⟨3519, 3535, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_42 :
    pcp036_odBoxOk 4
      ⟨3535, 3551, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_43 :
    pcp036_odBoxOk 4
      ⟨3551, 3567, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_44 :
    pcp036_odBoxOk 4
      ⟨3567, 3583, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_45 :
    pcp036_odBoxOk 4
      ⟨3583, 3599, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_46 :
    pcp036_odBoxOk 4
      ⟨3599, 3615, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_47 :
    pcp036_odBoxOk 4
      ⟨3615, 3631, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_48 :
    pcp036_odBoxOk 4
      ⟨3631, 3647, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_49 :
    pcp036_odBoxOk 4
      ⟨3647, 3663, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_50 :
    pcp036_odBoxOk 4
      ⟨3663, 3679, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_51 :
    pcp036_odBoxOk 4
      ⟨3679, 3695, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_52 :
    pcp036_odBoxOk 4
      ⟨3695, 3711, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_53 :
    pcp036_odBoxOk 4
      ⟨3711, 3743, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_54 :
    pcp036_odBoxOk 4
      ⟨3743, 3775, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_55 :
    pcp036_odBoxOk 4
      ⟨3775, 3807, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_56 :
    pcp036_odBoxOk 4
      ⟨3807, 3839, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_57 :
    pcp036_odBoxOk 4
      ⟨3839, 3871, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_58 :
    pcp036_odBoxOk 4
      ⟨3871, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_59 :
    pcp036_odBoxOk 4
      ⟨3903, 3935, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_60 :
    pcp036_odBoxOk 4
      ⟨3935, 3967, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_61 :
    pcp036_odBoxOk 4
      ⟨3967, 3999, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_62 :
    pcp036_odBoxOk 4
      ⟨3999, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_63 :
    pcp036_odBoxOk 4
      ⟨4031, 4063, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_64 :
    pcp036_odBoxOk 4
      ⟨4063, 4095, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_65 :
    pcp036_odBoxOk 4
      ⟨4095, 4127, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_66 :
    pcp036_odBoxOk 4
      ⟨4127, 4159, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_67 :
    pcp036_odBoxOk 4
      ⟨4159, 4223, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_68 :
    pcp036_odBoxOk 4
      ⟨4223, 4287, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_69 :
    pcp036_odBoxOk 4
      ⟨4287, 4351, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_70 :
    pcp036_odBoxOk 4
      ⟨4351, 4415, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_71 :
    pcp036_odBoxOk 4
      ⟨4415, 4479, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_72 :
    pcp036_odBoxOk 4
      ⟨4479, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_73 :
    pcp036_odBoxOk 4
      ⟨4543, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_74 :
    pcp036_odBoxOk 4
      ⟨4607, 4671, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_75 :
    pcp036_odBoxOk 4
      ⟨4671, 4735, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_76 :
    pcp036_odBoxOk 4
      ⟨4735, 4799, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_77 :
    pcp036_odBoxOk 4
      ⟨4799, 4863, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_78 :
    pcp036_odBoxOk 4
      ⟨4863, 4927, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_79 :
    pcp036_odBoxOk 4
      ⟨4927, 4991, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_80 :
    pcp036_odBoxOk 4
      ⟨4991, 5119, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_81 :
    pcp036_odBoxOk 4
      ⟨5119, 5247, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_82 :
    pcp036_odBoxOk 4
      ⟨5247, 5375, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_83 :
    pcp036_odBoxOk 4
      ⟨5375, 5503, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_84 :
    pcp036_odBoxOk 4
      ⟨5503, 5631, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_85 :
    pcp036_odBoxOk 4
      ⟨5631, 5759, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_86 :
    pcp036_odBoxOk 4
      ⟨5759, 5887, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_87 :
    pcp036_odBoxOk 4
      ⟨5887, 6015, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_88 :
    pcp036_odBoxOk 4
      ⟨6015, 6143, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_89 :
    pcp036_odBoxOk 4
      ⟨6143, 6271, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_90 :
    pcp036_odBoxOk 4
      ⟨6271, 6399, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_91 :
    pcp036_odBoxOk 4
      ⟨6399, 6655, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_92 :
    pcp036_odBoxOk 4
      ⟨6655, 6911, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_93 :
    pcp036_odBoxOk 4
      ⟨6911, 7167, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_94 :
    pcp036_odBoxOk 4
      ⟨7167, 7423, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_95 :
    pcp036_odBoxOk 4
      ⟨7423, 7679, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_96 :
    pcp036_odBoxOk 4
      ⟨7679, 7935, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_97 :
    pcp036_odBoxOk 4
      ⟨7935, 8191, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_98 :
    pcp036_odBoxOk 4
      ⟨8191, 8447, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_99 :
    pcp036_odBoxOk 4
      ⟨8447, 8703, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_100 :
    pcp036_odBoxOk 4
      ⟨8703, 9215, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_101 :
    pcp036_odBoxOk 4
      ⟨9215, 9727, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_102 :
    pcp036_odBoxOk 4
      ⟨9727, 10239, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_103 :
    pcp036_odBoxOk 4
      ⟨10239, 10751, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_104 :
    pcp036_odBoxOk 4
      ⟨10751, 11263, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_105 :
    pcp036_odBoxOk 4
      ⟨11263, 11775, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_106 :
    pcp036_odBoxOk 4
      ⟨11775, 12287, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_107 :
    pcp036_odBoxOk 4
      ⟨12287, 12799, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_108 :
    pcp036_odBoxOk 4
      ⟨12799, 13823, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_109 :
    pcp036_odBoxOk 4
      ⟨13823, 14847, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_110 :
    pcp036_odBoxOk 4
      ⟨14847, 15871, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_111 :
    pcp036_odBoxOk 4
      ⟨15871, 16895, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_112 :
    pcp036_odBoxOk 4
      ⟨16895, 17919, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_113 :
    pcp036_odBoxOk 4
      ⟨17919, 18943, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_114 :
    pcp036_odBoxOk 4
      ⟨18943, 19967, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_115 :
    pcp036_odBoxOk 4
      ⟨19967, 20991, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_116 :
    pcp036_odBoxOk 4
      ⟨20991, 22015, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_117 :
    pcp036_odBoxOk 4
      ⟨22015, 24063, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od4_s1_118 :
    pcp036_odBoxOk 4
      ⟨24063, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp036_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3247, 3249, 512, 48, 16, 1, false⟩, ⟨3249, 3251, 512, 48, 15, 1, false⟩,
   ⟨3251, 3255, 512, 42, 18, 2, false⟩, ⟨3255, 3259, 512, 42, 17, 1, false⟩,
   ⟨3259, 3263, 512, 42, 15, 1, false⟩, ⟨3263, 3267, 512, 42, 15, 1, false⟩,
   ⟨3267, 3271, 512, 42, 15, 1, false⟩, ⟨3271, 3275, 512, 42, 14, 1, false⟩,
   ⟨3275, 3279, 512, 42, 14, 1, false⟩, ⟨3279, 3283, 512, 42, 14, 1, false⟩,
   ⟨3283, 3287, 512, 42, 14, 1, false⟩, ⟨3287, 3291, 512, 42, 14, 1, false⟩,
   ⟨3291, 3295, 512, 42, 13, 1, false⟩, ⟨3295, 3299, 512, 42, 13, 1, false⟩,
   ⟨3299, 3303, 512, 42, 13, 1, false⟩, ⟨3303, 3307, 512, 42, 13, 1, false⟩,
   ⟨3307, 3311, 512, 42, 13, 1, false⟩, ⟨3311, 3315, 512, 42, 13, 1, false⟩,
   ⟨3315, 3319, 512, 42, 13, 1, false⟩, ⟨3319, 3327, 512, 42, 17, 1, false⟩,
   ⟨3327, 3335, 512, 42, 15, 1, false⟩, ⟨3335, 3343, 512, 42, 14, 1, false⟩,
   ⟨3343, 3351, 512, 42, 14, 1, false⟩, ⟨3351, 3359, 512, 42, 13, 1, false⟩,
   ⟨3359, 3367, 512, 42, 13, 1, false⟩, ⟨3367, 3375, 512, 42, 13, 1, false⟩,
   ⟨3375, 3383, 512, 42, 13, 1, false⟩, ⟨3383, 3391, 512, 42, 12, 1, false⟩,
   ⟨3391, 3399, 512, 42, 12, 1, false⟩, ⟨3399, 3407, 512, 42, 12, 1, false⟩,
   ⟨3407, 3415, 512, 42, 12, 1, false⟩, ⟨3415, 3423, 512, 42, 12, 1, false⟩,
   ⟨3423, 3431, 512, 42, 12, 1, false⟩, ⟨3431, 3439, 512, 42, 11, 1, false⟩,
   ⟨3439, 3447, 512, 42, 11, 1, false⟩, ⟨3447, 3455, 512, 42, 11, 1, false⟩,
   ⟨3455, 3463, 512, 42, 11, 1, false⟩, ⟨3463, 3471, 512, 42, 11, 1, false⟩,
   ⟨3471, 3487, 512, 42, 16, 1, false⟩, ⟨3487, 3503, 512, 42, 13, 1, false⟩,
   ⟨3503, 3519, 512, 42, 12, 1, false⟩, ⟨3519, 3535, 512, 42, 11, 1, false⟩,
   ⟨3535, 3551, 512, 42, 11, 1, false⟩, ⟨3551, 3567, 512, 42, 11, 1, false⟩,
   ⟨3567, 3583, 512, 42, 11, 1, false⟩, ⟨3583, 3599, 512, 42, 10, 1, false⟩,
   ⟨3599, 3615, 512, 41, 10, 1, false⟩, ⟨3615, 3631, 512, 41, 10, 1, false⟩,
   ⟨3631, 3647, 512, 41, 10, 1, false⟩, ⟨3647, 3663, 512, 41, 10, 1, false⟩,
   ⟨3663, 3679, 512, 41, 9, 1, false⟩, ⟨3679, 3695, 512, 41, 9, 1, false⟩,
   ⟨3695, 3711, 512, 41, 9, 1, false⟩, ⟨3711, 3743, 512, 41, 13, 1, false⟩,
   ⟨3743, 3775, 512, 41, 11, 1, false⟩, ⟨3775, 3807, 512, 41, 10, 1, false⟩,
   ⟨3807, 3839, 512, 41, 10, 1, false⟩, ⟨3839, 3871, 512, 41, 9, 1, false⟩,
   ⟨3871, 3903, 512, 41, 9, 1, false⟩, ⟨3903, 3935, 512, 41, 9, 1, false⟩]
def pcp036_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨3935, 3967, 512, 41, 9, 1, false⟩, ⟨3967, 3999, 512, 41, 9, 1, false⟩,
   ⟨3999, 4031, 512, 41, 8, 1, false⟩, ⟨4031, 4063, 512, 41, 8, 1, false⟩,
   ⟨4063, 4095, 512, 41, 8, 1, false⟩, ⟨4095, 4127, 512, 41, 8, 1, false⟩,
   ⟨4127, 4159, 512, 40, 8, 1, false⟩, ⟨4159, 4223, 512, 40, 10, 1, false⟩,
   ⟨4223, 4287, 512, 40, 9, 1, false⟩, ⟨4287, 4351, 512, 40, 9, 1, false⟩,
   ⟨4351, 4415, 512, 40, 8, 1, false⟩, ⟨4415, 4479, 512, 40, 8, 1, false⟩,
   ⟨4479, 4543, 512, 40, 7, 1, false⟩, ⟨4543, 4607, 512, 40, 7, 1, false⟩,
   ⟨4607, 4671, 512, 40, 7, 1, false⟩, ⟨4671, 4735, 512, 39, 7, 1, false⟩,
   ⟨4735, 4799, 512, 39, 7, 1, false⟩, ⟨4799, 4863, 512, 39, 7, 1, false⟩,
   ⟨4863, 4927, 512, 39, 7, 1, false⟩, ⟨4927, 4991, 512, 39, 6, 1, false⟩,
   ⟨4991, 5119, 512, 39, 9, 1, false⟩, ⟨5119, 5247, 512, 39, 7, 1, false⟩,
   ⟨5247, 5375, 512, 38, 7, 1, false⟩, ⟨5375, 5503, 512, 38, 7, 1, false⟩,
   ⟨5503, 5631, 512, 38, 7, 1, false⟩, ⟨5631, 5759, 512, 38, 6, 1, false⟩,
   ⟨5759, 5887, 512, 37, 6, 1, false⟩, ⟨5887, 6015, 512, 37, 5, 1, false⟩,
   ⟨6015, 6143, 512, 37, 5, 1, false⟩, ⟨6143, 6271, 512, 37, 5, 1, false⟩,
   ⟨6271, 6399, 512, 36, 5, 1, false⟩, ⟨6399, 6655, 512, 36, 7, 1, false⟩,
   ⟨6655, 6911, 512, 36, 7, 1, false⟩, ⟨6911, 7167, 512, 35, 6, 1, false⟩,
   ⟨7167, 7423, 512, 35, 5, 1, false⟩, ⟨7423, 7679, 512, 34, 5, 1, false⟩,
   ⟨7679, 7935, 512, 34, 7, 0, false⟩, ⟨7935, 8191, 512, 33, 6, 0, false⟩,
   ⟨8191, 8447, 512, 33, 5, 0, false⟩, ⟨8447, 8703, 512, 32, 5, 0, false⟩,
   ⟨8703, 9215, 512, 32, 7, 1, false⟩, ⟨9215, 9727, 512, 31, 7, 0, false⟩,
   ⟨9727, 10239, 512, 30, 6, 0, false⟩, ⟨10239, 10751, 512, 29, 5, 0, false⟩,
   ⟨10751, 11263, 512, 28, 5, 0, false⟩, ⟨11263, 11775, 512, 27, 5, 0, false⟩,
   ⟨11775, 12287, 512, 26, 4, 0, false⟩, ⟨12287, 12799, 512, 25, 4, 0, false⟩,
   ⟨12799, 13823, 512, 24, 7, 1, false⟩, ⟨13823, 14847, 512, 22, 6, 0, false⟩,
   ⟨14847, 15871, 512, 20, 5, 0, false⟩, ⟨15871, 16895, 512, 18, 5, 0, false⟩,
   ⟨16895, 17919, 512, 16, 5, 0, false⟩, ⟨17919, 18943, 512, 14, 4, 0, false⟩,
   ⟨18943, 19967, 512, 12, 4, 0, false⟩, ⟨19967, 20991, 512, 10, 4, 0, false⟩,
   ⟨20991, 22015, 512, 8, 4, 0, false⟩, ⟨22015, 24063, 512, 6, 5, 0, false⟩,
   ⟨24063, 24576, 512, 2, 2, 0, false⟩]
def pcp036_od4_s1_boxes : List OddFastBox :=
  pcp036_od4_s1_boxes_c0 ++ pcp036_od4_s1_boxes_c1
private theorem pcp036_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 4 48 1 24576 512
      3935 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 4 48 1 24576 512
      3247 512 (pcp036_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_59 <|
  hr
private theorem pcp036_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 4 48 1 24576 512
      3935 512 pcp036_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od4_s1_118 <|
  checkOddSegFast_nil (by decide)
theorem pcp036_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 4 48 1 24576 512
      3247 512 pcp036_od4_s1_boxes = true :=
  pcp036_od4_s1_ok_s0 <|
  pcp036_od4_s1_ok_last

theorem pcp036_od4_s1 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 4
        3247 512 24576 512) :=
  pcp036_oddSeg 4 3247 512 (by decide) 24576 512 (by decide)
    pcp036_od4_s1_boxes rfl pcp036_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
