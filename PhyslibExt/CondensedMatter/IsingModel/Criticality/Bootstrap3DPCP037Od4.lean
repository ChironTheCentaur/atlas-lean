/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP037Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[1311/1000,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp037_od4_s0_0 :
    pcp037_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_1 :
    pcp037_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_2 :
    pcp037_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_3 :
    pcp037_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_4 :
    pcp037_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_5 :
    pcp037_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_6 :
    pcp037_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_7 :
    pcp037_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_8 :
    pcp037_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_9 :
    pcp037_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_10 :
    pcp037_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_11 :
    pcp037_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_12 :
    pcp037_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_13 :
    pcp037_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_14 :
    pcp037_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_15 :
    pcp037_odBoxOk 4
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_16 :
    pcp037_odBoxOk 4
      ⟨374, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_17 :
    pcp037_odBoxOk 4
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_18 :
    pcp037_odBoxOk 4
      ⟨752, 753, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_19 :
    pcp037_odBoxOk 4
      ⟨753, 754, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s0_20 :
    pcp037_odBoxOk 4
      ⟨3016, 3017, 512, 49, 15, 2, false⟩ = true := by
  decide +kernel
def pcp037_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩,
   ⟨182, 183, 32, 43, 10, 1, false⟩, ⟨183, 184, 32, 43, 10, 1, false⟩,
   ⟨184, 185, 32, 43, 11, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 12, 1, false⟩, ⟨374, 375, 64, 43, 11, 1, false⟩,
   ⟨375, 376, 64, 43, 12, 1, false⟩, ⟨752, 753, 128, 43, 13, 1, false⟩,
   ⟨753, 754, 128, 43, 14, 1, false⟩, ⟨3016, 3017, 512, 49, 15, 2, false⟩]
theorem pcp037_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 4 48 1 3017 512 80 16 pcp037_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od4_s0 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 4
        80 16 3017 512) :=
  pcp037_oddSeg 4 80 16 (by decide) 3017 512 (by decide)
    pcp037_od4_s0_boxes rfl pcp037_od4_s0_ok

theorem pcp037_od4_s1_0 :
    pcp037_odBoxOk 4
      ⟨3169, 3171, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_1 :
    pcp037_odBoxOk 4
      ⟨3171, 3175, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_2 :
    pcp037_odBoxOk 4
      ⟨3175, 3183, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_3 :
    pcp037_odBoxOk 4
      ⟨3183, 3199, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_4 :
    pcp037_odBoxOk 4
      ⟨3199, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_5 :
    pcp037_odBoxOk 4
      ⟨3215, 3231, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_6 :
    pcp037_odBoxOk 4
      ⟨3231, 3263, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_7 :
    pcp037_odBoxOk 4
      ⟨3263, 3295, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_8 :
    pcp037_odBoxOk 4
      ⟨3295, 3327, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_9 :
    pcp037_odBoxOk 4
      ⟨3327, 3359, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_10 :
    pcp037_odBoxOk 4
      ⟨3359, 3391, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_11 :
    pcp037_odBoxOk 4
      ⟨3391, 3423, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_12 :
    pcp037_odBoxOk 4
      ⟨3423, 3487, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_13 :
    pcp037_odBoxOk 4
      ⟨3487, 3551, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_14 :
    pcp037_odBoxOk 4
      ⟨3551, 3615, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_15 :
    pcp037_odBoxOk 4
      ⟨3615, 3679, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_16 :
    pcp037_odBoxOk 4
      ⟨3679, 3743, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_17 :
    pcp037_odBoxOk 4
      ⟨3743, 3807, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_18 :
    pcp037_odBoxOk 4
      ⟨3807, 3871, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_19 :
    pcp037_odBoxOk 4
      ⟨3871, 3935, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_20 :
    pcp037_odBoxOk 4
      ⟨3935, 3999, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_21 :
    pcp037_odBoxOk 4
      ⟨3999, 4127, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_22 :
    pcp037_odBoxOk 4
      ⟨4127, 4255, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_23 :
    pcp037_odBoxOk 4
      ⟨4255, 4383, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_24 :
    pcp037_odBoxOk 4
      ⟨4383, 4511, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_25 :
    pcp037_odBoxOk 4
      ⟨4511, 4639, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_26 :
    pcp037_odBoxOk 4
      ⟨4639, 4767, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_27 :
    pcp037_odBoxOk 4
      ⟨4767, 4895, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_28 :
    pcp037_odBoxOk 4
      ⟨4895, 5023, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_29 :
    pcp037_odBoxOk 4
      ⟨5023, 5151, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_30 :
    pcp037_odBoxOk 4
      ⟨5151, 5279, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_31 :
    pcp037_odBoxOk 4
      ⟨5279, 5407, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_32 :
    pcp037_odBoxOk 4
      ⟨5407, 5535, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_33 :
    pcp037_odBoxOk 4
      ⟨5535, 5663, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_34 :
    pcp037_odBoxOk 4
      ⟨5663, 5919, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_35 :
    pcp037_odBoxOk 4
      ⟨5919, 6175, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_36 :
    pcp037_odBoxOk 4
      ⟨6175, 6431, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_37 :
    pcp037_odBoxOk 4
      ⟨6431, 6687, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_38 :
    pcp037_odBoxOk 4
      ⟨6687, 6943, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_39 :
    pcp037_odBoxOk 4
      ⟨6943, 7199, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_40 :
    pcp037_odBoxOk 4
      ⟨7199, 7455, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_41 :
    pcp037_odBoxOk 4
      ⟨7455, 7711, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_42 :
    pcp037_odBoxOk 4
      ⟨7711, 7967, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_43 :
    pcp037_odBoxOk 4
      ⟨7967, 8223, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_44 :
    pcp037_odBoxOk 4
      ⟨8223, 8735, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_45 :
    pcp037_odBoxOk 4
      ⟨8735, 9247, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_46 :
    pcp037_odBoxOk 4
      ⟨9247, 9759, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_47 :
    pcp037_odBoxOk 4
      ⟨9759, 10271, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_48 :
    pcp037_odBoxOk 4
      ⟨10271, 10783, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_49 :
    pcp037_odBoxOk 4
      ⟨10783, 11295, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_50 :
    pcp037_odBoxOk 4
      ⟨11295, 11807, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_51 :
    pcp037_odBoxOk 4
      ⟨11807, 12319, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_52 :
    pcp037_odBoxOk 4
      ⟨12319, 13343, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_53 :
    pcp037_odBoxOk 4
      ⟨13343, 14367, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_54 :
    pcp037_odBoxOk 4
      ⟨14367, 15391, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_55 :
    pcp037_odBoxOk 4
      ⟨15391, 16415, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_56 :
    pcp037_odBoxOk 4
      ⟨16415, 17439, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_57 :
    pcp037_odBoxOk 4
      ⟨17439, 18463, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_58 :
    pcp037_odBoxOk 4
      ⟨18463, 19487, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_59 :
    pcp037_odBoxOk 4
      ⟨19487, 20511, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_60 :
    pcp037_odBoxOk 4
      ⟨20511, 22559, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od4_s1_61 :
    pcp037_odBoxOk 4
      ⟨22559, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp037_od4_s1_boxes : List OddFastBox :=
  [⟨3169, 3171, 512, 48, 12, 1, false⟩, ⟨3171, 3175, 512, 42, 12, 1, false⟩,
   ⟨3175, 3183, 512, 42, 11, 1, false⟩, ⟨3183, 3199, 512, 42, 12, 1, false⟩,
   ⟨3199, 3215, 512, 42, 11, 1, false⟩, ⟨3215, 3231, 512, 42, 10, 1, false⟩,
   ⟨3231, 3263, 512, 42, 11, 1, false⟩, ⟨3263, 3295, 512, 42, 10, 1, false⟩,
   ⟨3295, 3327, 512, 42, 9, 1, false⟩, ⟨3327, 3359, 512, 42, 9, 1, false⟩,
   ⟨3359, 3391, 512, 42, 9, 1, false⟩, ⟨3391, 3423, 512, 42, 8, 1, false⟩,
   ⟨3423, 3487, 512, 42, 10, 1, false⟩, ⟨3487, 3551, 512, 42, 9, 1, false⟩,
   ⟨3551, 3615, 512, 42, 8, 1, false⟩, ⟨3615, 3679, 512, 41, 8, 1, false⟩,
   ⟨3679, 3743, 512, 41, 8, 1, false⟩, ⟨3743, 3807, 512, 41, 7, 1, false⟩,
   ⟨3807, 3871, 512, 41, 7, 1, false⟩, ⟨3871, 3935, 512, 41, 7, 1, false⟩,
   ⟨3935, 3999, 512, 41, 7, 1, false⟩, ⟨3999, 4127, 512, 41, 9, 1, false⟩,
   ⟨4127, 4255, 512, 40, 8, 1, false⟩, ⟨4255, 4383, 512, 40, 7, 1, false⟩,
   ⟨4383, 4511, 512, 40, 7, 1, false⟩, ⟨4511, 4639, 512, 40, 7, 1, false⟩,
   ⟨4639, 4767, 512, 39, 7, 1, false⟩, ⟨4767, 4895, 512, 39, 7, 1, false⟩,
   ⟨4895, 5023, 512, 39, 6, 1, false⟩, ⟨5023, 5151, 512, 39, 6, 1, false⟩,
   ⟨5151, 5279, 512, 38, 6, 1, false⟩, ⟨5279, 5407, 512, 38, 6, 1, false⟩,
   ⟨5407, 5535, 512, 38, 6, 1, false⟩, ⟨5535, 5663, 512, 38, 5, 1, false⟩,
   ⟨5663, 5919, 512, 37, 9, 1, false⟩, ⟨5919, 6175, 512, 37, 7, 1, false⟩,
   ⟨6175, 6431, 512, 36, 7, 1, false⟩, ⟨6431, 6687, 512, 36, 6, 1, false⟩,
   ⟨6687, 6943, 512, 35, 6, 1, false⟩, ⟨6943, 7199, 512, 35, 5, 1, false⟩,
   ⟨7199, 7455, 512, 34, 5, 1, false⟩, ⟨7455, 7711, 512, 34, 5, 1, false⟩,
   ⟨7711, 7967, 512, 33, 5, 1, false⟩, ⟨7967, 8223, 512, 33, 5, 1, false⟩,
   ⟨8223, 8735, 512, 32, 7, 1, false⟩, ⟨8735, 9247, 512, 31, 6, 1, false⟩,
   ⟨9247, 9759, 512, 30, 5, 1, false⟩, ⟨9759, 10271, 512, 29, 5, 1, false⟩,
   ⟨10271, 10783, 512, 28, 6, 0, false⟩, ⟨10783, 11295, 512, 27, 5, 0, false⟩,
   ⟨11295, 11807, 512, 26, 5, 0, false⟩, ⟨11807, 12319, 512, 25, 5, 0, false⟩,
   ⟨12319, 13343, 512, 24, 7, 1, false⟩, ⟨13343, 14367, 512, 22, 6, 0, false⟩,
   ⟨14367, 15391, 512, 20, 5, 0, false⟩, ⟨15391, 16415, 512, 18, 5, 0, false⟩,
   ⟨16415, 17439, 512, 16, 5, 0, false⟩, ⟨17439, 18463, 512, 14, 4, 0, false⟩,
   ⟨18463, 19487, 512, 12, 4, 0, false⟩, ⟨19487, 20511, 512, 10, 4, 0, false⟩,
   ⟨20511, 22559, 512, 8, 6, 0, false⟩, ⟨22559, 24576, 512, 4, 4, 0, false⟩]
theorem pcp037_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 4 48 1 24576 512 3169 512 pcp037_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od4_s1_61 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od4_s1 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 4
        3169 512 24576 512) :=
  pcp037_oddSeg 4 3169 512 (by decide) 24576 512 (by decide)
    pcp037_od4_s1_boxes rfl pcp037_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
