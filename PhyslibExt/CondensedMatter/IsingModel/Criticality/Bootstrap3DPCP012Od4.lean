/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP012Core

/-!
# Parent Odd Continuum Chunk 4 for `[5177/10000,324/625]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp012_od4_s0_0 :
    pcp012_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_1 :
    pcp012_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_2 :
    pcp012_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_3 :
    pcp012_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_4 :
    pcp012_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_5 :
    pcp012_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_6 :
    pcp012_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_7 :
    pcp012_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_8 :
    pcp012_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_9 :
    pcp012_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_10 :
    pcp012_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_11 :
    pcp012_odBoxOk 4
      ⟨93, 94, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_12 :
    pcp012_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_13 :
    pcp012_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_14 :
    pcp012_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_15 :
    pcp012_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_16 :
    pcp012_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_17 :
    pcp012_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_18 :
    pcp012_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_19 :
    pcp012_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_20 :
    pcp012_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_21 :
    pcp012_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_22 :
    pcp012_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_23 :
    pcp012_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_24 :
    pcp012_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_25 :
    pcp012_odBoxOk 4
      ⟨3138, 3139, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_26 :
    pcp012_odBoxOk 4
      ⟨6278, 6279, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s0_27 :
    pcp012_odBoxOk 4
      ⟨6279, 6280, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
def pcp012_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 14, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 85, 16, 43, 12, 1, true⟩, ⟨85, 87, 16, 43, 12, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩,
   ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩,
   ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩, ⟨93, 94, 16, 43, 13, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 11, 1, false⟩,
   ⟨192, 193, 32, 42, 12, 1, false⟩, ⟨386, 387, 64, 42, 11, 1, false⟩,
   ⟨387, 388, 64, 42, 11, 1, false⟩, ⟨388, 389, 64, 42, 12, 1, false⟩,
   ⟨389, 390, 64, 42, 13, 1, false⟩, ⟨390, 391, 64, 42, 15, 1, false⟩,
   ⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 15, 1, false⟩,
   ⟨1568, 1569, 256, 48, 15, 1, false⟩, ⟨3138, 3139, 512, 48, 15, 1, false⟩,
   ⟨6278, 6279, 1024, 48, 15, 1, false⟩, ⟨6279, 6280, 1024, 48, 19, 2, false⟩]
theorem pcp012_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 4 48 1 6280 1024 80 16 pcp012_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od4_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 4
        80 16 6280 1024) :=
  pcp012_oddSeg 4 80 16 (by decide) 6280 1024 (by decide)
    pcp012_od4_s0_boxes rfl pcp012_od4_s0_ok

theorem pcp012_od4_s1_0 :
    pcp012_odBoxOk 4
      ⟨3156, 3157, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_1 :
    pcp012_odBoxOk 4
      ⟨3157, 3159, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_2 :
    pcp012_odBoxOk 4
      ⟨3159, 3163, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_3 :
    pcp012_odBoxOk 4
      ⟨3163, 3171, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_4 :
    pcp012_odBoxOk 4
      ⟨3171, 3179, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_5 :
    pcp012_odBoxOk 4
      ⟨3179, 3187, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_6 :
    pcp012_odBoxOk 4
      ⟨3187, 3203, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_7 :
    pcp012_odBoxOk 4
      ⟨3203, 3219, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_8 :
    pcp012_odBoxOk 4
      ⟨3219, 3235, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_9 :
    pcp012_odBoxOk 4
      ⟨3235, 3251, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_10 :
    pcp012_odBoxOk 4
      ⟨3251, 3267, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_11 :
    pcp012_odBoxOk 4
      ⟨3267, 3299, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_12 :
    pcp012_odBoxOk 4
      ⟨3299, 3331, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_13 :
    pcp012_odBoxOk 4
      ⟨3331, 3363, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_14 :
    pcp012_odBoxOk 4
      ⟨3363, 3395, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_15 :
    pcp012_odBoxOk 4
      ⟨3395, 3427, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_16 :
    pcp012_odBoxOk 4
      ⟨3427, 3459, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_17 :
    pcp012_odBoxOk 4
      ⟨3459, 3491, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_18 :
    pcp012_odBoxOk 4
      ⟨3491, 3523, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_19 :
    pcp012_odBoxOk 4
      ⟨3523, 3587, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_20 :
    pcp012_odBoxOk 4
      ⟨3587, 3651, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_21 :
    pcp012_odBoxOk 4
      ⟨3651, 3715, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_22 :
    pcp012_odBoxOk 4
      ⟨3715, 3779, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_23 :
    pcp012_odBoxOk 4
      ⟨3779, 3843, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_24 :
    pcp012_odBoxOk 4
      ⟨3843, 3907, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_25 :
    pcp012_odBoxOk 4
      ⟨3907, 3971, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_26 :
    pcp012_odBoxOk 4
      ⟨3971, 4035, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_27 :
    pcp012_odBoxOk 4
      ⟨4035, 4099, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_28 :
    pcp012_odBoxOk 4
      ⟨4099, 4163, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_29 :
    pcp012_odBoxOk 4
      ⟨4163, 4227, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_30 :
    pcp012_odBoxOk 4
      ⟨4227, 4291, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_31 :
    pcp012_odBoxOk 4
      ⟨4291, 4355, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_32 :
    pcp012_odBoxOk 4
      ⟨4355, 4419, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_33 :
    pcp012_odBoxOk 4
      ⟨4419, 4483, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_34 :
    pcp012_odBoxOk 4
      ⟨4483, 4547, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_35 :
    pcp012_odBoxOk 4
      ⟨4547, 4611, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_36 :
    pcp012_odBoxOk 4
      ⟨4611, 4675, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_37 :
    pcp012_odBoxOk 4
      ⟨4675, 4739, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_38 :
    pcp012_odBoxOk 4
      ⟨4739, 4803, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_39 :
    pcp012_odBoxOk 4
      ⟨4803, 4867, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_40 :
    pcp012_odBoxOk 4
      ⟨4867, 4931, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_41 :
    pcp012_odBoxOk 4
      ⟨4931, 4995, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_42 :
    pcp012_odBoxOk 4
      ⟨4995, 5059, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_43 :
    pcp012_odBoxOk 4
      ⟨5059, 5091, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_44 :
    pcp012_odBoxOk 4
      ⟨5091, 5123, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_45 :
    pcp012_odBoxOk 4
      ⟨5123, 5155, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_46 :
    pcp012_odBoxOk 4
      ⟨5155, 5187, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_47 :
    pcp012_odBoxOk 4
      ⟨5187, 5219, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_48 :
    pcp012_odBoxOk 4
      ⟨5219, 5251, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_49 :
    pcp012_odBoxOk 4
      ⟨5251, 5283, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_50 :
    pcp012_odBoxOk 4
      ⟨5283, 5315, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_51 :
    pcp012_odBoxOk 4
      ⟨5315, 5347, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_52 :
    pcp012_odBoxOk 4
      ⟨5347, 5379, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_53 :
    pcp012_odBoxOk 4
      ⟨5379, 5411, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_54 :
    pcp012_odBoxOk 4
      ⟨5411, 5443, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_55 :
    pcp012_odBoxOk 4
      ⟨5443, 5475, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_56 :
    pcp012_odBoxOk 4
      ⟨5475, 5507, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_57 :
    pcp012_odBoxOk 4
      ⟨5507, 5539, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_58 :
    pcp012_odBoxOk 4
      ⟨5539, 5571, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_59 :
    pcp012_odBoxOk 4
      ⟨5571, 5603, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_60 :
    pcp012_odBoxOk 4
      ⟨5603, 5635, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_61 :
    pcp012_odBoxOk 4
      ⟨5635, 5667, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_62 :
    pcp012_odBoxOk 4
      ⟨5667, 5699, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_63 :
    pcp012_odBoxOk 4
      ⟨5699, 5731, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_64 :
    pcp012_odBoxOk 4
      ⟨5731, 5795, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_65 :
    pcp012_odBoxOk 4
      ⟨5795, 5859, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_66 :
    pcp012_odBoxOk 4
      ⟨5859, 5923, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_67 :
    pcp012_odBoxOk 4
      ⟨5923, 5987, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_68 :
    pcp012_odBoxOk 4
      ⟨5987, 6051, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_69 :
    pcp012_odBoxOk 4
      ⟨6051, 6115, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_70 :
    pcp012_odBoxOk 4
      ⟨6115, 6179, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_71 :
    pcp012_odBoxOk 4
      ⟨6179, 6243, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_72 :
    pcp012_odBoxOk 4
      ⟨6243, 6307, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_73 :
    pcp012_odBoxOk 4
      ⟨6307, 6435, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_74 :
    pcp012_odBoxOk 4
      ⟨6435, 6563, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_75 :
    pcp012_odBoxOk 4
      ⟨6563, 6691, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_76 :
    pcp012_odBoxOk 4
      ⟨6691, 6819, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_77 :
    pcp012_odBoxOk 4
      ⟨6819, 6947, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_78 :
    pcp012_odBoxOk 4
      ⟨6947, 7075, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_79 :
    pcp012_odBoxOk 4
      ⟨7075, 7203, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_80 :
    pcp012_odBoxOk 4
      ⟨7203, 7331, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_81 :
    pcp012_odBoxOk 4
      ⟨7331, 7459, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_82 :
    pcp012_odBoxOk 4
      ⟨7459, 7715, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_83 :
    pcp012_odBoxOk 4
      ⟨7715, 7971, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_84 :
    pcp012_odBoxOk 4
      ⟨7971, 8227, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_85 :
    pcp012_odBoxOk 4
      ⟨8227, 8483, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_86 :
    pcp012_odBoxOk 4
      ⟨8483, 8739, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_87 :
    pcp012_odBoxOk 4
      ⟨8739, 8995, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_88 :
    pcp012_odBoxOk 4
      ⟨8995, 9251, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_89 :
    pcp012_odBoxOk 4
      ⟨9251, 9507, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_90 :
    pcp012_odBoxOk 4
      ⟨9507, 9763, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_91 :
    pcp012_odBoxOk 4
      ⟨9763, 10019, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_92 :
    pcp012_odBoxOk 4
      ⟨10019, 10531, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_93 :
    pcp012_odBoxOk 4
      ⟨10531, 11043, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_94 :
    pcp012_odBoxOk 4
      ⟨11043, 11555, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_95 :
    pcp012_odBoxOk 4
      ⟨11555, 12067, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_96 :
    pcp012_odBoxOk 4
      ⟨12067, 12579, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_97 :
    pcp012_odBoxOk 4
      ⟨12579, 13091, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_98 :
    pcp012_odBoxOk 4
      ⟨13091, 13603, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_99 :
    pcp012_odBoxOk 4
      ⟨13603, 14115, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_100 :
    pcp012_odBoxOk 4
      ⟨14115, 14627, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_101 :
    pcp012_odBoxOk 4
      ⟨14627, 15139, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_102 :
    pcp012_odBoxOk 4
      ⟨15139, 16163, 512, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_103 :
    pcp012_odBoxOk 4
      ⟨16163, 17187, 512, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_104 :
    pcp012_odBoxOk 4
      ⟨17187, 18211, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_105 :
    pcp012_odBoxOk 4
      ⟨18211, 19235, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_106 :
    pcp012_odBoxOk 4
      ⟨19235, 20259, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_107 :
    pcp012_odBoxOk 4
      ⟨20259, 21283, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_108 :
    pcp012_odBoxOk 4
      ⟨21283, 22307, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_109 :
    pcp012_odBoxOk 4
      ⟨22307, 23331, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od4_s1_110 :
    pcp012_odBoxOk 4
      ⟨23331, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3156, 3157, 512, 48, 13, 1, false⟩, ⟨3157, 3159, 512, 48, 13, 1, false⟩,
   ⟨3159, 3163, 512, 42, 13, 1, false⟩, ⟨3163, 3171, 512, 42, 14, 1, false⟩,
   ⟨3171, 3179, 512, 42, 13, 1, false⟩, ⟨3179, 3187, 512, 42, 12, 1, false⟩,
   ⟨3187, 3203, 512, 42, 15, 1, false⟩, ⟨3203, 3219, 512, 42, 12, 1, false⟩,
   ⟨3219, 3235, 512, 42, 11, 1, false⟩, ⟨3235, 3251, 512, 42, 11, 1, false⟩,
   ⟨3251, 3267, 512, 42, 10, 1, false⟩, ⟨3267, 3299, 512, 42, 13, 1, false⟩,
   ⟨3299, 3331, 512, 42, 11, 1, false⟩, ⟨3331, 3363, 512, 42, 10, 1, false⟩,
   ⟨3363, 3395, 512, 42, 9, 1, false⟩, ⟨3395, 3427, 512, 42, 9, 1, false⟩,
   ⟨3427, 3459, 512, 42, 9, 1, false⟩, ⟨3459, 3491, 512, 42, 9, 1, false⟩,
   ⟨3491, 3523, 512, 42, 8, 1, false⟩, ⟨3523, 3587, 512, 42, 12, 1, false⟩,
   ⟨3587, 3651, 512, 41, 10, 1, false⟩, ⟨3651, 3715, 512, 41, 9, 1, false⟩,
   ⟨3715, 3779, 512, 41, 9, 1, false⟩, ⟨3779, 3843, 512, 41, 8, 1, false⟩,
   ⟨3843, 3907, 512, 41, 8, 1, false⟩, ⟨3907, 3971, 512, 41, 8, 1, false⟩,
   ⟨3971, 4035, 512, 41, 8, 1, false⟩, ⟨4035, 4099, 512, 41, 8, 1, false⟩,
   ⟨4099, 4163, 512, 40, 8, 1, false⟩, ⟨4163, 4227, 512, 40, 8, 1, false⟩,
   ⟨4227, 4291, 512, 40, 8, 1, false⟩, ⟨4291, 4355, 512, 40, 8, 1, false⟩,
   ⟨4355, 4419, 512, 40, 8, 1, false⟩, ⟨4419, 4483, 512, 40, 8, 1, false⟩,
   ⟨4483, 4547, 512, 40, 8, 1, false⟩, ⟨4547, 4611, 512, 40, 8, 1, false⟩,
   ⟨4611, 4675, 512, 39, 8, 1, false⟩, ⟨4675, 4739, 512, 39, 8, 1, false⟩,
   ⟨4739, 4803, 512, 39, 8, 1, false⟩, ⟨4803, 4867, 512, 39, 8, 1, false⟩,
   ⟨4867, 4931, 512, 39, 9, 1, false⟩, ⟨4931, 4995, 512, 39, 9, 1, false⟩,
   ⟨4995, 5059, 512, 39, 10, 1, false⟩, ⟨5059, 5091, 512, 39, 8, 1, false⟩,
   ⟨5091, 5123, 512, 39, 8, 1, false⟩, ⟨5123, 5155, 512, 38, 8, 1, false⟩,
   ⟨5155, 5187, 512, 38, 8, 1, false⟩, ⟨5187, 5219, 512, 38, 8, 1, false⟩,
   ⟨5219, 5251, 512, 38, 9, 1, false⟩, ⟨5251, 5283, 512, 38, 9, 1, false⟩,
   ⟨5283, 5315, 512, 38, 9, 1, false⟩, ⟨5315, 5347, 512, 38, 9, 1, false⟩,
   ⟨5347, 5379, 512, 38, 9, 1, false⟩, ⟨5379, 5411, 512, 38, 9, 1, false⟩,
   ⟨5411, 5443, 512, 38, 9, 1, false⟩, ⟨5443, 5475, 512, 38, 9, 1, false⟩,
   ⟨5475, 5507, 512, 38, 9, 1, false⟩, ⟨5507, 5539, 512, 38, 9, 1, false⟩,
   ⟨5539, 5571, 512, 38, 9, 1, false⟩, ⟨5571, 5603, 512, 38, 9, 1, false⟩]
def pcp012_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5603, 5635, 512, 38, 8, 1, false⟩, ⟨5635, 5667, 512, 37, 8, 1, false⟩,
   ⟨5667, 5699, 512, 37, 8, 1, false⟩, ⟨5699, 5731, 512, 37, 7, 1, false⟩,
   ⟨5731, 5795, 512, 37, 10, 1, false⟩, ⟨5795, 5859, 512, 37, 9, 1, false⟩,
   ⟨5859, 5923, 512, 37, 8, 1, false⟩, ⟨5923, 5987, 512, 37, 7, 1, false⟩,
   ⟨5987, 6051, 512, 37, 7, 1, false⟩, ⟨6051, 6115, 512, 37, 7, 1, false⟩,
   ⟨6115, 6179, 512, 37, 7, 1, false⟩, ⟨6179, 6243, 512, 36, 7, 1, false⟩,
   ⟨6243, 6307, 512, 36, 6, 1, false⟩, ⟨6307, 6435, 512, 36, 8, 1, false⟩,
   ⟨6435, 6563, 512, 36, 7, 1, false⟩, ⟨6563, 6691, 512, 36, 7, 1, false⟩,
   ⟨6691, 6819, 512, 35, 6, 1, false⟩, ⟨6819, 6947, 512, 35, 6, 1, false⟩,
   ⟨6947, 7075, 512, 35, 6, 1, false⟩, ⟨7075, 7203, 512, 35, 6, 1, false⟩,
   ⟨7203, 7331, 512, 34, 5, 1, false⟩, ⟨7331, 7459, 512, 34, 5, 1, false⟩,
   ⟨7459, 7715, 512, 34, 8, 1, false⟩, ⟨7715, 7971, 512, 33, 6, 1, false⟩,
   ⟨7971, 8227, 512, 33, 6, 1, false⟩, ⟨8227, 8483, 512, 32, 6, 1, false⟩,
   ⟨8483, 8739, 512, 32, 6, 0, false⟩, ⟨8739, 8995, 512, 31, 5, 0, false⟩,
   ⟨8995, 9251, 512, 31, 5, 0, false⟩, ⟨9251, 9507, 512, 30, 5, 0, false⟩,
   ⟨9507, 9763, 512, 30, 5, 0, false⟩, ⟨9763, 10019, 512, 29, 4, 0, false⟩,
   ⟨10019, 10531, 512, 29, 7, 1, false⟩, ⟨10531, 11043, 512, 28, 6, 0, false⟩,
   ⟨11043, 11555, 512, 27, 5, 0, false⟩, ⟨11555, 12067, 512, 26, 5, 0, false⟩,
   ⟨12067, 12579, 512, 25, 5, 0, false⟩, ⟨12579, 13091, 512, 24, 5, 0, false⟩,
   ⟨13091, 13603, 512, 23, 4, 0, false⟩, ⟨13603, 14115, 512, 22, 4, 0, false⟩,
   ⟨14115, 14627, 512, 21, 4, 0, false⟩, ⟨14627, 15139, 512, 20, 4, 0, false⟩,
   ⟨15139, 16163, 512, 19, 7, 0, false⟩, ⟨16163, 17187, 512, 17, 6, 0, false⟩,
   ⟨17187, 18211, 512, 15, 5, 0, false⟩, ⟨18211, 19235, 512, 13, 5, 0, false⟩,
   ⟨19235, 20259, 512, 11, 5, 0, false⟩, ⟨20259, 21283, 512, 9, 5, 0, false⟩,
   ⟨21283, 22307, 512, 7, 4, 0, false⟩, ⟨22307, 23331, 512, 5, 4, 0, false⟩,
   ⟨23331, 24576, 512, 3, 3, 0, false⟩]
def pcp012_od4_s1_boxes : List OddFastBox :=
  pcp012_od4_s1_boxes_c0 ++ pcp012_od4_s1_boxes_c1
private theorem pcp012_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 4 48 1 24576 512
      5603 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 4 48 1 24576 512
      3156 512 (pcp012_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_59 <|
  hr
private theorem pcp012_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 4 48 1 24576 512
      5603 512 pcp012_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od4_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp012_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 4 48 1 24576 512
      3156 512 pcp012_od4_s1_boxes = true :=
  pcp012_od4_s1_ok_s0 <|
  pcp012_od4_s1_ok_last

theorem pcp012_od4_s1 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 4
        3156 512 24576 512) :=
  pcp012_oddSeg 4 3156 512 (by decide) 24576 512 (by decide)
    pcp012_od4_s1_boxes rfl pcp012_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
