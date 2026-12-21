/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP060Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[137/100,2199/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp060_od6_s0_0 :
    pcp060_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_1 :
    pcp060_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_2 :
    pcp060_odBoxOk 6
      ⟨228, 229, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_3 :
    pcp060_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_4 :
    pcp060_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_5 :
    pcp060_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_6 :
    pcp060_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_7 :
    pcp060_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_8 :
    pcp060_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_9 :
    pcp060_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_10 :
    pcp060_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_11 :
    pcp060_odBoxOk 6
      ⟨474, 475, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_12 :
    pcp060_odBoxOk 6
      ⟨475, 476, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_13 :
    pcp060_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_14 :
    pcp060_odBoxOk 6
      ⟨477, 478, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_15 :
    pcp060_odBoxOk 6
      ⟨478, 479, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_16 :
    pcp060_odBoxOk 6
      ⟨958, 959, 128, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_17 :
    pcp060_odBoxOk 6
      ⟨959, 960, 128, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_18 :
    pcp060_odBoxOk 6
      ⟨1920, 1921, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_19 :
    pcp060_odBoxOk 6
      ⟨1921, 1922, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s0_20 :
    pcp060_odBoxOk 6
      ⟨3844, 3845, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
def pcp060_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 12, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨228, 229, 32, 41, 9, 1, true⟩, ⟨229, 230, 32, 41, 10, 1, true⟩,
   ⟨230, 231, 32, 41, 10, 1, true⟩, ⟨231, 232, 32, 41, 10, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 11, 1, true⟩, ⟨235, 236, 32, 41, 11, 1, true⟩,
   ⟨236, 237, 32, 41, 12, 1, true⟩, ⟨474, 475, 64, 41, 11, 1, true⟩,
   ⟨475, 476, 64, 41, 11, 1, true⟩, ⟨476, 477, 64, 41, 11, 1, true⟩,
   ⟨477, 478, 64, 41, 12, 1, true⟩, ⟨478, 479, 64, 41, 13, 1, true⟩,
   ⟨958, 959, 128, 41, 12, 1, true⟩, ⟨959, 960, 128, 41, 13, 1, true⟩,
   ⟨1920, 1921, 256, 47, 13, 1, false⟩, ⟨1921, 1922, 256, 47, 14, 1, false⟩,
   ⟨3844, 3845, 512, 47, 16, 1, false⟩]
theorem pcp060_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 3845 512 112 16 pcp060_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp060_od6_s0 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 6
        112 16 3845 512) :=
  pcp060_oddSeg 6 112 16 (by decide) 3845 512 (by decide)
    pcp060_od6_s0_boxes rfl pcp060_od6_s0_ok

theorem pcp060_od6_s1_0 :
    pcp060_odBoxOk 6
      ⟨3917, 3919, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_1 :
    pcp060_odBoxOk 6
      ⟨3919, 3923, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_2 :
    pcp060_odBoxOk 6
      ⟨3923, 3927, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_3 :
    pcp060_odBoxOk 6
      ⟨3927, 3935, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_4 :
    pcp060_odBoxOk 6
      ⟨3935, 3943, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_5 :
    pcp060_odBoxOk 6
      ⟨3943, 3951, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_6 :
    pcp060_odBoxOk 6
      ⟨3951, 3959, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_7 :
    pcp060_odBoxOk 6
      ⟨3959, 3967, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_8 :
    pcp060_odBoxOk 6
      ⟨3967, 3983, 512, 41, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_9 :
    pcp060_odBoxOk 6
      ⟨3983, 3999, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_10 :
    pcp060_odBoxOk 6
      ⟨3999, 4015, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_11 :
    pcp060_odBoxOk 6
      ⟨4015, 4031, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_12 :
    pcp060_odBoxOk 6
      ⟨4031, 4047, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_13 :
    pcp060_odBoxOk 6
      ⟨4047, 4063, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_14 :
    pcp060_odBoxOk 6
      ⟨4063, 4079, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_15 :
    pcp060_odBoxOk 6
      ⟨4079, 4095, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_16 :
    pcp060_odBoxOk 6
      ⟨4095, 4111, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_17 :
    pcp060_odBoxOk 6
      ⟨4111, 4127, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_18 :
    pcp060_odBoxOk 6
      ⟨4127, 4159, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_19 :
    pcp060_odBoxOk 6
      ⟨4159, 4191, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_20 :
    pcp060_odBoxOk 6
      ⟨4191, 4223, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_21 :
    pcp060_odBoxOk 6
      ⟨4223, 4255, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_22 :
    pcp060_odBoxOk 6
      ⟨4255, 4287, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_23 :
    pcp060_odBoxOk 6
      ⟨4287, 4319, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_24 :
    pcp060_odBoxOk 6
      ⟨4319, 4351, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_25 :
    pcp060_odBoxOk 6
      ⟨4351, 4383, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_26 :
    pcp060_odBoxOk 6
      ⟨4383, 4415, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_27 :
    pcp060_odBoxOk 6
      ⟨4415, 4447, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_28 :
    pcp060_odBoxOk 6
      ⟨4447, 4479, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_29 :
    pcp060_odBoxOk 6
      ⟨4479, 4511, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_30 :
    pcp060_odBoxOk 6
      ⟨4511, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_31 :
    pcp060_odBoxOk 6
      ⟨4543, 4575, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_32 :
    pcp060_odBoxOk 6
      ⟨4575, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_33 :
    pcp060_odBoxOk 6
      ⟨4607, 4639, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_34 :
    pcp060_odBoxOk 6
      ⟨4639, 4671, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_35 :
    pcp060_odBoxOk 6
      ⟨4671, 4703, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_36 :
    pcp060_odBoxOk 6
      ⟨4703, 4767, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_37 :
    pcp060_odBoxOk 6
      ⟨4767, 4831, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_38 :
    pcp060_odBoxOk 6
      ⟨4831, 4895, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_39 :
    pcp060_odBoxOk 6
      ⟨4895, 4959, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_40 :
    pcp060_odBoxOk 6
      ⟨4959, 5023, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_41 :
    pcp060_odBoxOk 6
      ⟨5023, 5087, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_42 :
    pcp060_odBoxOk 6
      ⟨5087, 5151, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_43 :
    pcp060_odBoxOk 6
      ⟨5151, 5215, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_44 :
    pcp060_odBoxOk 6
      ⟨5215, 5279, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_45 :
    pcp060_odBoxOk 6
      ⟨5279, 5343, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_46 :
    pcp060_odBoxOk 6
      ⟨5343, 5407, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_47 :
    pcp060_odBoxOk 6
      ⟨5407, 5471, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_48 :
    pcp060_odBoxOk 6
      ⟨5471, 5535, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_49 :
    pcp060_odBoxOk 6
      ⟨5535, 5599, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_50 :
    pcp060_odBoxOk 6
      ⟨5599, 5663, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_51 :
    pcp060_odBoxOk 6
      ⟨5663, 5727, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_52 :
    pcp060_odBoxOk 6
      ⟨5727, 5791, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_53 :
    pcp060_odBoxOk 6
      ⟨5791, 5855, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_54 :
    pcp060_odBoxOk 6
      ⟨5855, 5919, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_55 :
    pcp060_odBoxOk 6
      ⟨5919, 5983, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_56 :
    pcp060_odBoxOk 6
      ⟨5983, 6047, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_57 :
    pcp060_odBoxOk 6
      ⟨6047, 6111, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_58 :
    pcp060_odBoxOk 6
      ⟨6111, 6175, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_59 :
    pcp060_odBoxOk 6
      ⟨6175, 6239, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_60 :
    pcp060_odBoxOk 6
      ⟨6239, 6303, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_61 :
    pcp060_odBoxOk 6
      ⟨6303, 6367, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_62 :
    pcp060_odBoxOk 6
      ⟨6367, 6431, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_63 :
    pcp060_odBoxOk 6
      ⟨6431, 6495, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_64 :
    pcp060_odBoxOk 6
      ⟨6495, 6559, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_65 :
    pcp060_odBoxOk 6
      ⟨6559, 6623, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_66 :
    pcp060_odBoxOk 6
      ⟨6623, 6687, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_67 :
    pcp060_odBoxOk 6
      ⟨6687, 6751, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_68 :
    pcp060_odBoxOk 6
      ⟨6751, 6815, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_69 :
    pcp060_odBoxOk 6
      ⟨6815, 6879, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_70 :
    pcp060_odBoxOk 6
      ⟨6879, 6943, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_71 :
    pcp060_odBoxOk 6
      ⟨6943, 7007, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_72 :
    pcp060_odBoxOk 6
      ⟨7007, 7135, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_73 :
    pcp060_odBoxOk 6
      ⟨7135, 7263, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_74 :
    pcp060_odBoxOk 6
      ⟨7263, 7391, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_75 :
    pcp060_odBoxOk 6
      ⟨7391, 7519, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_76 :
    pcp060_odBoxOk 6
      ⟨7519, 7647, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_77 :
    pcp060_odBoxOk 6
      ⟨7647, 7775, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_78 :
    pcp060_odBoxOk 6
      ⟨7775, 7903, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_79 :
    pcp060_odBoxOk 6
      ⟨7903, 8031, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_80 :
    pcp060_odBoxOk 6
      ⟨8031, 8159, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_81 :
    pcp060_odBoxOk 6
      ⟨8159, 8287, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_82 :
    pcp060_odBoxOk 6
      ⟨8287, 8415, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_83 :
    pcp060_odBoxOk 6
      ⟨8415, 8543, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_84 :
    pcp060_odBoxOk 6
      ⟨8543, 8671, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_85 :
    pcp060_odBoxOk 6
      ⟨8671, 8799, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_86 :
    pcp060_odBoxOk 6
      ⟨8799, 8927, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_87 :
    pcp060_odBoxOk 6
      ⟨8927, 9055, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_88 :
    pcp060_odBoxOk 6
      ⟨9055, 9183, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_89 :
    pcp060_odBoxOk 6
      ⟨9183, 9439, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_90 :
    pcp060_odBoxOk 6
      ⟨9439, 9695, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_91 :
    pcp060_odBoxOk 6
      ⟨9695, 9951, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_92 :
    pcp060_odBoxOk 6
      ⟨9951, 10207, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_93 :
    pcp060_odBoxOk 6
      ⟨10207, 10463, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_94 :
    pcp060_odBoxOk 6
      ⟨10463, 10719, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_95 :
    pcp060_odBoxOk 6
      ⟨10719, 10975, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_96 :
    pcp060_odBoxOk 6
      ⟨10975, 11231, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_97 :
    pcp060_odBoxOk 6
      ⟨11231, 11487, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_98 :
    pcp060_odBoxOk 6
      ⟨11487, 11743, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_99 :
    pcp060_odBoxOk 6
      ⟨11743, 11999, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_100 :
    pcp060_odBoxOk 6
      ⟨11999, 12255, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_101 :
    pcp060_odBoxOk 6
      ⟨12255, 12511, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_102 :
    pcp060_odBoxOk 6
      ⟨12511, 12767, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_103 :
    pcp060_odBoxOk 6
      ⟨12767, 13023, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_104 :
    pcp060_odBoxOk 6
      ⟨13023, 13535, 512, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_105 :
    pcp060_odBoxOk 6
      ⟨13535, 14047, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_106 :
    pcp060_odBoxOk 6
      ⟨14047, 14559, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_107 :
    pcp060_odBoxOk 6
      ⟨14559, 15071, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_108 :
    pcp060_odBoxOk 6
      ⟨15071, 15583, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_109 :
    pcp060_odBoxOk 6
      ⟨15583, 16095, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_110 :
    pcp060_odBoxOk 6
      ⟨16095, 16607, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_111 :
    pcp060_odBoxOk 6
      ⟨16607, 17119, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_112 :
    pcp060_odBoxOk 6
      ⟨17119, 17631, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_113 :
    pcp060_odBoxOk 6
      ⟨17631, 18143, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_114 :
    pcp060_odBoxOk 6
      ⟨18143, 18655, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_115 :
    pcp060_odBoxOk 6
      ⟨18655, 19167, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_116 :
    pcp060_odBoxOk 6
      ⟨19167, 19679, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_117 :
    pcp060_odBoxOk 6
      ⟨19679, 20191, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_118 :
    pcp060_odBoxOk 6
      ⟨20191, 21215, 512, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_119 :
    pcp060_odBoxOk 6
      ⟨21215, 22239, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_120 :
    pcp060_odBoxOk 6
      ⟨22239, 23263, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_121 :
    pcp060_odBoxOk 6
      ⟨46526, 47839, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od6_s1_122 :
    pcp060_odBoxOk 6
      ⟨47839, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp060_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3917, 3919, 512, 47, 14, 1, false⟩, ⟨3919, 3923, 512, 41, 13, 1, false⟩,
   ⟨3923, 3927, 512, 41, 12, 1, false⟩, ⟨3927, 3935, 512, 41, 14, 1, false⟩,
   ⟨3935, 3943, 512, 41, 12, 1, false⟩, ⟨3943, 3951, 512, 41, 11, 1, false⟩,
   ⟨3951, 3959, 512, 41, 11, 1, false⟩, ⟨3959, 3967, 512, 41, 11, 1, false⟩,
   ⟨3967, 3983, 512, 41, 16, 1, false⟩, ⟨3983, 3999, 512, 41, 11, 1, false⟩,
   ⟨3999, 4015, 512, 41, 10, 1, false⟩, ⟨4015, 4031, 512, 41, 10, 1, false⟩,
   ⟨4031, 4047, 512, 41, 9, 1, false⟩, ⟨4047, 4063, 512, 41, 9, 1, false⟩,
   ⟨4063, 4079, 512, 41, 9, 1, false⟩, ⟨4079, 4095, 512, 41, 9, 1, false⟩,
   ⟨4095, 4111, 512, 41, 9, 1, false⟩, ⟨4111, 4127, 512, 40, 9, 1, false⟩,
   ⟨4127, 4159, 512, 40, 11, 1, false⟩, ⟨4159, 4191, 512, 40, 9, 1, false⟩,
   ⟨4191, 4223, 512, 40, 9, 1, false⟩, ⟨4223, 4255, 512, 40, 9, 1, false⟩,
   ⟨4255, 4287, 512, 40, 9, 1, false⟩, ⟨4287, 4319, 512, 40, 8, 1, false⟩,
   ⟨4319, 4351, 512, 40, 8, 1, false⟩, ⟨4351, 4383, 512, 40, 7, 1, false⟩,
   ⟨4383, 4415, 512, 40, 7, 1, false⟩, ⟨4415, 4447, 512, 40, 7, 1, false⟩,
   ⟨4447, 4479, 512, 40, 7, 1, false⟩, ⟨4479, 4511, 512, 40, 7, 1, false⟩,
   ⟨4511, 4543, 512, 40, 7, 1, false⟩, ⟨4543, 4575, 512, 40, 7, 1, false⟩,
   ⟨4575, 4607, 512, 40, 7, 1, false⟩, ⟨4607, 4639, 512, 40, 7, 1, false⟩,
   ⟨4639, 4671, 512, 39, 7, 1, false⟩, ⟨4671, 4703, 512, 39, 7, 1, false⟩,
   ⟨4703, 4767, 512, 39, 9, 1, false⟩, ⟨4767, 4831, 512, 39, 9, 1, false⟩,
   ⟨4831, 4895, 512, 39, 8, 1, false⟩, ⟨4895, 4959, 512, 39, 8, 1, false⟩,
   ⟨4959, 5023, 512, 39, 7, 1, false⟩, ⟨5023, 5087, 512, 39, 7, 1, false⟩,
   ⟨5087, 5151, 512, 39, 7, 1, false⟩, ⟨5151, 5215, 512, 38, 7, 1, false⟩,
   ⟨5215, 5279, 512, 38, 7, 1, false⟩, ⟨5279, 5343, 512, 38, 7, 1, false⟩,
   ⟨5343, 5407, 512, 38, 7, 1, false⟩, ⟨5407, 5471, 512, 38, 7, 1, false⟩,
   ⟨5471, 5535, 512, 38, 7, 1, false⟩, ⟨5535, 5599, 512, 38, 7, 1, false⟩,
   ⟨5599, 5663, 512, 38, 7, 1, false⟩, ⟨5663, 5727, 512, 37, 7, 1, false⟩,
   ⟨5727, 5791, 512, 37, 7, 1, false⟩, ⟨5791, 5855, 512, 37, 7, 1, false⟩,
   ⟨5855, 5919, 512, 37, 7, 1, false⟩, ⟨5919, 5983, 512, 37, 7, 1, false⟩,
   ⟨5983, 6047, 512, 37, 7, 1, false⟩, ⟨6047, 6111, 512, 37, 7, 1, false⟩,
   ⟨6111, 6175, 512, 37, 6, 1, false⟩, ⟨6175, 6239, 512, 36, 6, 1, false⟩]
def pcp060_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6239, 6303, 512, 36, 6, 1, false⟩, ⟨6303, 6367, 512, 36, 6, 1, false⟩,
   ⟨6367, 6431, 512, 36, 6, 1, false⟩, ⟨6431, 6495, 512, 36, 6, 1, false⟩,
   ⟨6495, 6559, 512, 36, 5, 1, false⟩, ⟨6559, 6623, 512, 36, 5, 1, false⟩,
   ⟨6623, 6687, 512, 36, 5, 1, false⟩, ⟨6687, 6751, 512, 35, 5, 1, false⟩,
   ⟨6751, 6815, 512, 35, 5, 1, false⟩, ⟨6815, 6879, 512, 35, 5, 1, false⟩,
   ⟨6879, 6943, 512, 35, 5, 1, false⟩, ⟨6943, 7007, 512, 35, 5, 1, false⟩,
   ⟨7007, 7135, 512, 35, 9, 1, false⟩, ⟨7135, 7263, 512, 35, 7, 1, false⟩,
   ⟨7263, 7391, 512, 34, 7, 1, false⟩, ⟨7391, 7519, 512, 34, 7, 1, false⟩,
   ⟨7519, 7647, 512, 34, 6, 1, false⟩, ⟨7647, 7775, 512, 34, 6, 1, false⟩,
   ⟨7775, 7903, 512, 33, 5, 1, false⟩, ⟨7903, 8031, 512, 33, 5, 1, false⟩,
   ⟨8031, 8159, 512, 33, 5, 1, false⟩, ⟨8159, 8287, 512, 33, 5, 1, false⟩,
   ⟨8287, 8415, 512, 32, 5, 1, false⟩, ⟨8415, 8543, 512, 32, 5, 1, false⟩,
   ⟨8543, 8671, 512, 32, 5, 1, false⟩, ⟨8671, 8799, 512, 32, 5, 1, false⟩,
   ⟨8799, 8927, 512, 31, 5, 1, false⟩, ⟨8927, 9055, 512, 31, 5, 1, false⟩,
   ⟨9055, 9183, 512, 31, 5, 1, false⟩, ⟨9183, 9439, 512, 31, 7, 1, false⟩,
   ⟨9439, 9695, 512, 30, 6, 1, false⟩, ⟨9695, 9951, 512, 30, 5, 1, false⟩,
   ⟨9951, 10207, 512, 29, 5, 1, false⟩, ⟨10207, 10463, 512, 29, 5, 1, false⟩,
   ⟨10463, 10719, 512, 28, 5, 1, false⟩, ⟨10719, 10975, 512, 28, 5, 1, false⟩,
   ⟨10975, 11231, 512, 27, 5, 1, false⟩, ⟨11231, 11487, 512, 27, 7, 0, false⟩,
   ⟨11487, 11743, 512, 26, 5, 0, false⟩, ⟨11743, 11999, 512, 26, 5, 0, false⟩,
   ⟨11999, 12255, 512, 25, 5, 0, false⟩, ⟨12255, 12511, 512, 25, 5, 0, false⟩,
   ⟨12511, 12767, 512, 24, 5, 0, false⟩, ⟨12767, 13023, 512, 24, 5, 0, false⟩,
   ⟨13023, 13535, 512, 23, 6, 1, false⟩, ⟨13535, 14047, 512, 22, 5, 1, false⟩,
   ⟨14047, 14559, 512, 21, 6, 0, false⟩, ⟨14559, 15071, 512, 20, 5, 0, false⟩,
   ⟨15071, 15583, 512, 19, 5, 0, false⟩, ⟨15583, 16095, 512, 18, 5, 0, false⟩,
   ⟨16095, 16607, 512, 17, 5, 0, false⟩, ⟨16607, 17119, 512, 16, 5, 0, false⟩,
   ⟨17119, 17631, 512, 15, 4, 0, false⟩, ⟨17631, 18143, 512, 14, 4, 0, false⟩,
   ⟨18143, 18655, 512, 13, 4, 0, false⟩, ⟨18655, 19167, 512, 12, 4, 0, false⟩,
   ⟨19167, 19679, 512, 11, 4, 0, false⟩, ⟨19679, 20191, 512, 10, 4, 0, false⟩,
   ⟨20191, 21215, 512, 9, 6, 1, false⟩, ⟨21215, 22239, 512, 7, 5, 0, false⟩]
def pcp060_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨22239, 23263, 512, 5, 5, 0, false⟩, ⟨46526, 47839, 1024, 3, 3, 0, false⟩,
   ⟨47839, 49152, 1024, 2, 2, 0, false⟩]
def pcp060_od6_s1_boxes : List OddFastBox :=
  pcp060_od6_s1_boxes_c0 ++ pcp060_od6_s1_boxes_c1 ++ pcp060_od6_s1_boxes_c2
private theorem pcp060_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      6239 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      3917 512 (pcp060_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_59 <|
  hr
private theorem pcp060_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      22239 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      6239 512 (pcp060_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_119 <|
  hr
private theorem pcp060_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      22239 512 pcp060_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od6_s1_122 <|
  checkOddSegFast_nil (by decide)
theorem pcp060_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 6 48 1 49152 1024
      3917 512 pcp060_od6_s1_boxes = true :=
  pcp060_od6_s1_ok_s0 <|
  pcp060_od6_s1_ok_s1 <|
  pcp060_od6_s1_ok_last

theorem pcp060_od6_s1 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 6
        3917 512 49152 1024) :=
  pcp060_oddSeg 6 3917 512 (by decide) 49152 1024 (by decide)
    pcp060_od6_s1_boxes rfl pcp060_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
