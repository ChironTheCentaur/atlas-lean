/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Odd Continuum Chunk 2 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_od2_s0_0 :
    pcp039_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_1 :
    pcp039_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_2 :
    pcp039_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_3 :
    pcp039_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_4 :
    pcp039_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_5 :
    pcp039_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_6 :
    pcp039_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_7 :
    pcp039_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_8 :
    pcp039_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_9 :
    pcp039_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_10 :
    pcp039_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_11 :
    pcp039_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_12 :
    pcp039_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_13 :
    pcp039_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_14 :
    pcp039_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_15 :
    pcp039_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_16 :
    pcp039_odBoxOk 2
      ⟨231, 232, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_17 :
    pcp039_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_18 :
    pcp039_odBoxOk 2
      ⟨466, 467, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_19 :
    pcp039_odBoxOk 2
      ⟨467, 468, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_20 :
    pcp039_odBoxOk 2
      ⟨468, 469, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_21 :
    pcp039_odBoxOk 2
      ⟨469, 470, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_22 :
    pcp039_odBoxOk 2
      ⟨940, 941, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_23 :
    pcp039_odBoxOk 2
      ⟨941, 942, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_24 :
    pcp039_odBoxOk 2
      ⟨942, 943, 256, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_25 :
    pcp039_odBoxOk 2
      ⟨1886, 1887, 512, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_26 :
    pcp039_odBoxOk 2
      ⟨3774, 3775, 1024, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s0_27 :
    pcp039_odBoxOk 2
      ⟨3775, 3776, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp039_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 12, 1, true⟩,
   ⟨111, 112, 32, 45, 13, 1, true⟩, ⟨224, 225, 64, 45, 12, 1, false⟩,
   ⟨225, 226, 64, 45, 12, 1, false⟩, ⟨226, 227, 64, 45, 13, 1, false⟩,
   ⟨227, 228, 64, 45, 13, 1, false⟩, ⟨228, 229, 64, 45, 13, 1, false⟩,
   ⟨229, 230, 64, 45, 13, 1, false⟩, ⟨230, 231, 64, 45, 14, 1, false⟩,
   ⟨231, 232, 64, 45, 14, 1, false⟩, ⟨232, 233, 64, 45, 14, 1, false⟩,
   ⟨466, 467, 128, 45, 14, 1, false⟩, ⟨467, 468, 128, 45, 14, 1, false⟩,
   ⟨468, 469, 128, 45, 14, 1, false⟩, ⟨469, 470, 128, 45, 15, 1, false⟩,
   ⟨940, 941, 256, 51, 15, 1, false⟩, ⟨941, 942, 256, 51, 16, 1, false⟩,
   ⟨942, 943, 256, 51, 16, 2, false⟩, ⟨1886, 1887, 512, 51, 16, 2, false⟩,
   ⟨3774, 3775, 1024, 51, 16, 2, false⟩, ⟨3775, 3776, 1024, 51, 18, 2, false⟩]
theorem pcp039_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 2 48 1 3776 1024 24 8 pcp039_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od2_s0 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 2
        24 8 3776 1024) :=
  pcp039_oddSeg 2 24 8 (by decide) 3776 1024 (by decide)
    pcp039_od2_s0_boxes rfl pcp039_od2_s0_ok

theorem pcp039_od2_s1_0 :
    pcp039_odBoxOk 2
      ⟨2520, 2521, 512, 50, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_1 :
    pcp039_odBoxOk 2
      ⟨2521, 2523, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_2 :
    pcp039_odBoxOk 2
      ⟨2523, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_3 :
    pcp039_odBoxOk 2
      ⟨2527, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_4 :
    pcp039_odBoxOk 2
      ⟨2535, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_5 :
    pcp039_odBoxOk 2
      ⟨2551, 2567, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_6 :
    pcp039_odBoxOk 2
      ⟨2567, 2583, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_7 :
    pcp039_odBoxOk 2
      ⟨2583, 2615, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_8 :
    pcp039_odBoxOk 2
      ⟨2615, 2647, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_9 :
    pcp039_odBoxOk 2
      ⟨2647, 2679, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_10 :
    pcp039_odBoxOk 2
      ⟨2679, 2711, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_11 :
    pcp039_odBoxOk 2
      ⟨2711, 2743, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_12 :
    pcp039_odBoxOk 2
      ⟨2743, 2775, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_13 :
    pcp039_odBoxOk 2
      ⟨2775, 2807, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_14 :
    pcp039_odBoxOk 2
      ⟨2807, 2839, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_15 :
    pcp039_odBoxOk 2
      ⟨2839, 2871, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_16 :
    pcp039_odBoxOk 2
      ⟨2871, 2935, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_17 :
    pcp039_odBoxOk 2
      ⟨2935, 2999, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_18 :
    pcp039_odBoxOk 2
      ⟨2999, 3063, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_19 :
    pcp039_odBoxOk 2
      ⟨3063, 3127, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_20 :
    pcp039_odBoxOk 2
      ⟨3127, 3191, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_21 :
    pcp039_odBoxOk 2
      ⟨3191, 3255, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_22 :
    pcp039_odBoxOk 2
      ⟨3255, 3319, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_23 :
    pcp039_odBoxOk 2
      ⟨3319, 3383, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_24 :
    pcp039_odBoxOk 2
      ⟨3383, 3447, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_25 :
    pcp039_odBoxOk 2
      ⟨3447, 3511, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_26 :
    pcp039_odBoxOk 2
      ⟨3511, 3575, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_27 :
    pcp039_odBoxOk 2
      ⟨3575, 3639, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_28 :
    pcp039_odBoxOk 2
      ⟨3639, 3703, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_29 :
    pcp039_odBoxOk 2
      ⟨3703, 3767, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_30 :
    pcp039_odBoxOk 2
      ⟨3767, 3831, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_31 :
    pcp039_odBoxOk 2
      ⟨3831, 3895, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_32 :
    pcp039_odBoxOk 2
      ⟨3895, 3959, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_33 :
    pcp039_odBoxOk 2
      ⟨3959, 4023, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_34 :
    pcp039_odBoxOk 2
      ⟨4023, 4087, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_35 :
    pcp039_odBoxOk 2
      ⟨4087, 4151, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_36 :
    pcp039_odBoxOk 2
      ⟨4151, 4215, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_37 :
    pcp039_odBoxOk 2
      ⟨4215, 4279, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_38 :
    pcp039_odBoxOk 2
      ⟨4279, 4343, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_39 :
    pcp039_odBoxOk 2
      ⟨4343, 4407, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_40 :
    pcp039_odBoxOk 2
      ⟨4407, 4471, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_41 :
    pcp039_odBoxOk 2
      ⟨4471, 4535, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_42 :
    pcp039_odBoxOk 2
      ⟨4535, 4663, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_43 :
    pcp039_odBoxOk 2
      ⟨4663, 4791, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_44 :
    pcp039_odBoxOk 2
      ⟨4791, 4919, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_45 :
    pcp039_odBoxOk 2
      ⟨4919, 5047, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_46 :
    pcp039_odBoxOk 2
      ⟨5047, 5175, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_47 :
    pcp039_odBoxOk 2
      ⟨5175, 5303, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_48 :
    pcp039_odBoxOk 2
      ⟨5303, 5431, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_49 :
    pcp039_odBoxOk 2
      ⟨5431, 5559, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_50 :
    pcp039_odBoxOk 2
      ⟨5559, 5687, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_51 :
    pcp039_odBoxOk 2
      ⟨5687, 5815, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_52 :
    pcp039_odBoxOk 2
      ⟨5815, 5943, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_53 :
    pcp039_odBoxOk 2
      ⟨5943, 6071, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_54 :
    pcp039_odBoxOk 2
      ⟨6071, 6199, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_55 :
    pcp039_odBoxOk 2
      ⟨6199, 6327, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_56 :
    pcp039_odBoxOk 2
      ⟨6327, 6455, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_57 :
    pcp039_odBoxOk 2
      ⟨6455, 6583, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_58 :
    pcp039_odBoxOk 2
      ⟨6583, 6839, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_59 :
    pcp039_odBoxOk 2
      ⟨6839, 7095, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_60 :
    pcp039_odBoxOk 2
      ⟨7095, 7351, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_61 :
    pcp039_odBoxOk 2
      ⟨7351, 7607, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_62 :
    pcp039_odBoxOk 2
      ⟨7607, 7863, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_63 :
    pcp039_odBoxOk 2
      ⟨7863, 8119, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_64 :
    pcp039_odBoxOk 2
      ⟨8119, 8375, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_65 :
    pcp039_odBoxOk 2
      ⟨8375, 8631, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_66 :
    pcp039_odBoxOk 2
      ⟨8631, 8887, 512, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_67 :
    pcp039_odBoxOk 2
      ⟨8887, 9143, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_68 :
    pcp039_odBoxOk 2
      ⟨9143, 9655, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_69 :
    pcp039_odBoxOk 2
      ⟨9655, 10167, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_70 :
    pcp039_odBoxOk 2
      ⟨10167, 10679, 512, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_71 :
    pcp039_odBoxOk 2
      ⟨10679, 11191, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_72 :
    pcp039_odBoxOk 2
      ⟨11191, 11703, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_73 :
    pcp039_odBoxOk 2
      ⟨11703, 12215, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_74 :
    pcp039_odBoxOk 2
      ⟨12215, 12727, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_75 :
    pcp039_odBoxOk 2
      ⟨12727, 13239, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_76 :
    pcp039_odBoxOk 2
      ⟨13239, 13751, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_77 :
    pcp039_odBoxOk 2
      ⟨13751, 14775, 512, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_78 :
    pcp039_odBoxOk 2
      ⟨14775, 15799, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_79 :
    pcp039_odBoxOk 2
      ⟨15799, 16823, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_80 :
    pcp039_odBoxOk 2
      ⟨16823, 17847, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_81 :
    pcp039_odBoxOk 2
      ⟨17847, 18871, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_82 :
    pcp039_odBoxOk 2
      ⟨18871, 19895, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_83 :
    pcp039_odBoxOk 2
      ⟨19895, 20919, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_84 :
    pcp039_odBoxOk 2
      ⟨20919, 21943, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_85 :
    pcp039_odBoxOk 2
      ⟨21943, 22967, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od2_s1_86 :
    pcp039_odBoxOk 2
      ⟨22967, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp039_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2520, 2521, 512, 50, 15, 2, false⟩, ⟨2521, 2523, 512, 50, 14, 1, false⟩,
   ⟨2523, 2527, 512, 44, 13, 1, false⟩, ⟨2527, 2535, 512, 44, 12, 1, false⟩,
   ⟨2535, 2551, 512, 44, 12, 1, false⟩, ⟨2551, 2567, 512, 44, 11, 1, false⟩,
   ⟨2567, 2583, 512, 43, 11, 1, false⟩, ⟨2583, 2615, 512, 43, 13, 1, false⟩,
   ⟨2615, 2647, 512, 43, 11, 1, false⟩, ⟨2647, 2679, 512, 43, 10, 1, false⟩,
   ⟨2679, 2711, 512, 43, 10, 1, false⟩, ⟨2711, 2743, 512, 43, 9, 1, false⟩,
   ⟨2743, 2775, 512, 43, 9, 1, false⟩, ⟨2775, 2807, 512, 43, 9, 1, false⟩,
   ⟨2807, 2839, 512, 43, 9, 1, false⟩, ⟨2839, 2871, 512, 43, 9, 1, false⟩,
   ⟨2871, 2935, 512, 43, 11, 1, false⟩, ⟨2935, 2999, 512, 43, 9, 1, false⟩,
   ⟨2999, 3063, 512, 43, 9, 1, false⟩, ⟨3063, 3127, 512, 43, 9, 1, false⟩,
   ⟨3127, 3191, 512, 42, 9, 1, false⟩, ⟨3191, 3255, 512, 42, 8, 1, false⟩,
   ⟨3255, 3319, 512, 42, 8, 1, false⟩, ⟨3319, 3383, 512, 42, 8, 1, false⟩,
   ⟨3383, 3447, 512, 42, 7, 1, false⟩, ⟨3447, 3511, 512, 42, 7, 1, false⟩,
   ⟨3511, 3575, 512, 42, 7, 1, false⟩, ⟨3575, 3639, 512, 42, 7, 1, false⟩,
   ⟨3639, 3703, 512, 41, 7, 1, false⟩, ⟨3703, 3767, 512, 41, 7, 1, false⟩,
   ⟨3767, 3831, 512, 41, 7, 1, false⟩, ⟨3831, 3895, 512, 41, 7, 1, false⟩,
   ⟨3895, 3959, 512, 41, 7, 1, false⟩, ⟨3959, 4023, 512, 41, 7, 1, false⟩,
   ⟨4023, 4087, 512, 41, 7, 1, false⟩, ⟨4087, 4151, 512, 41, 7, 1, false⟩,
   ⟨4151, 4215, 512, 40, 7, 1, false⟩, ⟨4215, 4279, 512, 40, 7, 1, false⟩,
   ⟨4279, 4343, 512, 40, 7, 1, false⟩, ⟨4343, 4407, 512, 40, 7, 1, false⟩,
   ⟨4407, 4471, 512, 40, 7, 1, false⟩, ⟨4471, 4535, 512, 40, 6, 1, false⟩,
   ⟨4535, 4663, 512, 40, 10, 1, false⟩, ⟨4663, 4791, 512, 39, 9, 1, false⟩,
   ⟨4791, 4919, 512, 39, 8, 1, false⟩, ⟨4919, 5047, 512, 39, 8, 1, false⟩,
   ⟨5047, 5175, 512, 39, 7, 1, false⟩, ⟨5175, 5303, 512, 38, 7, 1, false⟩,
   ⟨5303, 5431, 512, 38, 7, 1, false⟩, ⟨5431, 5559, 512, 38, 7, 1, false⟩,
   ⟨5559, 5687, 512, 38, 6, 1, false⟩, ⟨5687, 5815, 512, 37, 6, 1, false⟩,
   ⟨5815, 5943, 512, 37, 6, 1, false⟩, ⟨5943, 6071, 512, 37, 6, 1, false⟩,
   ⟨6071, 6199, 512, 37, 5, 1, false⟩, ⟨6199, 6327, 512, 36, 5, 1, false⟩,
   ⟨6327, 6455, 512, 36, 5, 1, false⟩, ⟨6455, 6583, 512, 36, 5, 1, false⟩,
   ⟨6583, 6839, 512, 36, 7, 1, false⟩, ⟨6839, 7095, 512, 35, 6, 1, false⟩]
def pcp039_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7095, 7351, 512, 35, 6, 1, false⟩, ⟨7351, 7607, 512, 34, 5, 1, false⟩,
   ⟨7607, 7863, 512, 34, 5, 1, false⟩, ⟨7863, 8119, 512, 33, 5, 1, false⟩,
   ⟨8119, 8375, 512, 33, 5, 1, false⟩, ⟨8375, 8631, 512, 32, 5, 1, false⟩,
   ⟨8631, 8887, 512, 32, 4, 1, false⟩, ⟨8887, 9143, 512, 31, 4, 1, false⟩,
   ⟨9143, 9655, 512, 31, 6, 1, false⟩, ⟨9655, 10167, 512, 30, 6, 1, false⟩,
   ⟨10167, 10679, 512, 29, 7, 0, false⟩, ⟨10679, 11191, 512, 28, 6, 0, false⟩,
   ⟨11191, 11703, 512, 27, 5, 0, false⟩, ⟨11703, 12215, 512, 26, 5, 0, false⟩,
   ⟨12215, 12727, 512, 25, 4, 0, false⟩, ⟨12727, 13239, 512, 24, 4, 0, false⟩,
   ⟨13239, 13751, 512, 23, 4, 0, false⟩, ⟨13751, 14775, 512, 22, 6, 1, false⟩,
   ⟨14775, 15799, 512, 20, 6, 0, false⟩, ⟨15799, 16823, 512, 18, 5, 0, false⟩,
   ⟨16823, 17847, 512, 16, 5, 0, false⟩, ⟨17847, 18871, 512, 14, 5, 0, false⟩,
   ⟨18871, 19895, 512, 12, 4, 0, false⟩, ⟨19895, 20919, 512, 10, 4, 0, false⟩,
   ⟨20919, 21943, 512, 8, 4, 0, false⟩, ⟨21943, 22967, 512, 6, 4, 0, false⟩,
   ⟨22967, 24576, 512, 4, 4, 0, false⟩]
def pcp039_od2_s1_boxes : List OddFastBox :=
  pcp039_od2_s1_boxes_c0 ++ pcp039_od2_s1_boxes_c1
private theorem pcp039_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 2 48 1 24576 512
      7095 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 2 48 1 24576 512
      2520 512 (pcp039_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_59 <|
  hr
private theorem pcp039_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 2 48 1 24576 512
      7095 512 pcp039_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od2_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp039_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 2 48 1 24576 512
      2520 512 pcp039_od2_s1_boxes = true :=
  pcp039_od2_s1_ok_s0 <|
  pcp039_od2_s1_ok_last

theorem pcp039_od2_s1 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 2
        2520 512 24576 512) :=
  pcp039_oddSeg 2 2520 512 (by decide) 24576 512 (by decide)
    pcp039_od2_s1_boxes rfl pcp039_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
