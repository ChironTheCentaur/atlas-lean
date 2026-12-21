/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od4_s0_0 :
    pcp017_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_1 :
    pcp017_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_2 :
    pcp017_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_3 :
    pcp017_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_4 :
    pcp017_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_5 :
    pcp017_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_6 :
    pcp017_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_7 :
    pcp017_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_8 :
    pcp017_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_9 :
    pcp017_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_10 :
    pcp017_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_11 :
    pcp017_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_12 :
    pcp017_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_13 :
    pcp017_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_14 :
    pcp017_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_15 :
    pcp017_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_16 :
    pcp017_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_17 :
    pcp017_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_18 :
    pcp017_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_19 :
    pcp017_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_20 :
    pcp017_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_21 :
    pcp017_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_22 :
    pcp017_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_23 :
    pcp017_odBoxOk 4
      ⟨386, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_24 :
    pcp017_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_25 :
    pcp017_odBoxOk 4
      ⟨1550, 1551, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s0_26 :
    pcp017_odBoxOk 4
      ⟨3102, 3103, 512, 48, 20, 2, false⟩ = true := by
  decide +kernel
def pcp017_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 11, 1, false⟩, ⟨384, 385, 64, 42, 11, 1, false⟩,
   ⟨385, 386, 64, 42, 12, 1, false⟩, ⟨386, 387, 64, 42, 14, 1, false⟩,
   ⟨774, 775, 128, 42, 13, 1, false⟩, ⟨1550, 1551, 256, 48, 14, 1, false⟩,
   ⟨3102, 3103, 512, 48, 20, 2, false⟩]
theorem pcp017_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 3103 512 80 16 pcp017_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od4_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 4
        80 16 3103 512) :=
  pcp017_oddSeg 4 80 16 (by decide) 3103 512 (by decide)
    pcp017_od4_s0_boxes rfl pcp017_od4_s0_ok

theorem pcp017_od4_s1_0 :
    pcp017_odBoxOk 4
      ⟨3183, 3185, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_1 :
    pcp017_odBoxOk 4
      ⟨3185, 3189, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_2 :
    pcp017_odBoxOk 4
      ⟨3189, 3197, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_3 :
    pcp017_odBoxOk 4
      ⟨3197, 3205, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_4 :
    pcp017_odBoxOk 4
      ⟨3205, 3213, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_5 :
    pcp017_odBoxOk 4
      ⟨3213, 3229, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_6 :
    pcp017_odBoxOk 4
      ⟨3229, 3245, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_7 :
    pcp017_odBoxOk 4
      ⟨3245, 3261, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_8 :
    pcp017_odBoxOk 4
      ⟨3261, 3277, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_9 :
    pcp017_odBoxOk 4
      ⟨3277, 3293, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_10 :
    pcp017_odBoxOk 4
      ⟨3293, 3309, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_11 :
    pcp017_odBoxOk 4
      ⟨3309, 3325, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_12 :
    pcp017_odBoxOk 4
      ⟨3325, 3341, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_13 :
    pcp017_odBoxOk 4
      ⟨3341, 3373, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_14 :
    pcp017_odBoxOk 4
      ⟨3373, 3405, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_15 :
    pcp017_odBoxOk 4
      ⟨3405, 3437, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_16 :
    pcp017_odBoxOk 4
      ⟨3437, 3469, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_17 :
    pcp017_odBoxOk 4
      ⟨3469, 3501, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_18 :
    pcp017_odBoxOk 4
      ⟨3501, 3533, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_19 :
    pcp017_odBoxOk 4
      ⟨3533, 3565, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_20 :
    pcp017_odBoxOk 4
      ⟨3565, 3597, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_21 :
    pcp017_odBoxOk 4
      ⟨3597, 3629, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_22 :
    pcp017_odBoxOk 4
      ⟨3629, 3661, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_23 :
    pcp017_odBoxOk 4
      ⟨3661, 3693, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_24 :
    pcp017_odBoxOk 4
      ⟨3693, 3725, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_25 :
    pcp017_odBoxOk 4
      ⟨3725, 3757, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_26 :
    pcp017_odBoxOk 4
      ⟨3757, 3789, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_27 :
    pcp017_odBoxOk 4
      ⟨3789, 3821, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_28 :
    pcp017_odBoxOk 4
      ⟨3821, 3853, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_29 :
    pcp017_odBoxOk 4
      ⟨3853, 3885, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_30 :
    pcp017_odBoxOk 4
      ⟨3885, 3917, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_31 :
    pcp017_odBoxOk 4
      ⟨3917, 3949, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_32 :
    pcp017_odBoxOk 4
      ⟨3949, 3981, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_33 :
    pcp017_odBoxOk 4
      ⟨3981, 4013, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_34 :
    pcp017_odBoxOk 4
      ⟨4013, 4045, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_35 :
    pcp017_odBoxOk 4
      ⟨4045, 4109, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_36 :
    pcp017_odBoxOk 4
      ⟨4109, 4173, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_37 :
    pcp017_odBoxOk 4
      ⟨4173, 4237, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_38 :
    pcp017_odBoxOk 4
      ⟨4237, 4301, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_39 :
    pcp017_odBoxOk 4
      ⟨4301, 4365, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_40 :
    pcp017_odBoxOk 4
      ⟨4365, 4429, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_41 :
    pcp017_odBoxOk 4
      ⟨4429, 4493, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_42 :
    pcp017_odBoxOk 4
      ⟨4493, 4557, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_43 :
    pcp017_odBoxOk 4
      ⟨4557, 4621, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_44 :
    pcp017_odBoxOk 4
      ⟨4621, 4653, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_45 :
    pcp017_odBoxOk 4
      ⟨4653, 4685, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_46 :
    pcp017_odBoxOk 4
      ⟨4685, 4717, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_47 :
    pcp017_odBoxOk 4
      ⟨4717, 4749, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_48 :
    pcp017_odBoxOk 4
      ⟨4749, 4781, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_49 :
    pcp017_odBoxOk 4
      ⟨4781, 4813, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_50 :
    pcp017_odBoxOk 4
      ⟨4813, 4845, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_51 :
    pcp017_odBoxOk 4
      ⟨4845, 4877, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_52 :
    pcp017_odBoxOk 4
      ⟨4877, 4909, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_53 :
    pcp017_odBoxOk 4
      ⟨4909, 4941, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_54 :
    pcp017_odBoxOk 4
      ⟨4941, 4973, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_55 :
    pcp017_odBoxOk 4
      ⟨4973, 5005, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_56 :
    pcp017_odBoxOk 4
      ⟨5005, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_57 :
    pcp017_odBoxOk 4
      ⟨5037, 5069, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_58 :
    pcp017_odBoxOk 4
      ⟨5069, 5101, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_59 :
    pcp017_odBoxOk 4
      ⟨5101, 5133, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_60 :
    pcp017_odBoxOk 4
      ⟨5133, 5165, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_61 :
    pcp017_odBoxOk 4
      ⟨5165, 5197, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_62 :
    pcp017_odBoxOk 4
      ⟨5197, 5229, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_63 :
    pcp017_odBoxOk 4
      ⟨5229, 5261, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_64 :
    pcp017_odBoxOk 4
      ⟨5261, 5325, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_65 :
    pcp017_odBoxOk 4
      ⟨5325, 5389, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_66 :
    pcp017_odBoxOk 4
      ⟨5389, 5453, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_67 :
    pcp017_odBoxOk 4
      ⟨5453, 5517, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_68 :
    pcp017_odBoxOk 4
      ⟨5517, 5581, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_69 :
    pcp017_odBoxOk 4
      ⟨5581, 5645, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_70 :
    pcp017_odBoxOk 4
      ⟨5645, 5709, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_71 :
    pcp017_odBoxOk 4
      ⟨5709, 5773, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_72 :
    pcp017_odBoxOk 4
      ⟨5773, 5837, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_73 :
    pcp017_odBoxOk 4
      ⟨5837, 5901, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_74 :
    pcp017_odBoxOk 4
      ⟨5901, 5965, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_75 :
    pcp017_odBoxOk 4
      ⟨5965, 6029, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_76 :
    pcp017_odBoxOk 4
      ⟨6029, 6093, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_77 :
    pcp017_odBoxOk 4
      ⟨6093, 6157, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_78 :
    pcp017_odBoxOk 4
      ⟨6157, 6221, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_79 :
    pcp017_odBoxOk 4
      ⟨6221, 6285, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_80 :
    pcp017_odBoxOk 4
      ⟨6285, 6349, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_81 :
    pcp017_odBoxOk 4
      ⟨6349, 6413, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_82 :
    pcp017_odBoxOk 4
      ⟨6413, 6477, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_83 :
    pcp017_odBoxOk 4
      ⟨6477, 6541, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_84 :
    pcp017_odBoxOk 4
      ⟨6541, 6605, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_85 :
    pcp017_odBoxOk 4
      ⟨6605, 6733, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_86 :
    pcp017_odBoxOk 4
      ⟨6733, 6861, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_87 :
    pcp017_odBoxOk 4
      ⟨6861, 6989, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_88 :
    pcp017_odBoxOk 4
      ⟨6989, 7117, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_89 :
    pcp017_odBoxOk 4
      ⟨7117, 7245, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_90 :
    pcp017_odBoxOk 4
      ⟨7245, 7373, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_91 :
    pcp017_odBoxOk 4
      ⟨7373, 7501, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_92 :
    pcp017_odBoxOk 4
      ⟨7501, 7629, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_93 :
    pcp017_odBoxOk 4
      ⟨7629, 7757, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_94 :
    pcp017_odBoxOk 4
      ⟨7757, 7885, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_95 :
    pcp017_odBoxOk 4
      ⟨7885, 8013, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_96 :
    pcp017_odBoxOk 4
      ⟨8013, 8141, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_97 :
    pcp017_odBoxOk 4
      ⟨8141, 8269, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_98 :
    pcp017_odBoxOk 4
      ⟨8269, 8397, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_99 :
    pcp017_odBoxOk 4
      ⟨8397, 8525, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_100 :
    pcp017_odBoxOk 4
      ⟨8525, 8653, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_101 :
    pcp017_odBoxOk 4
      ⟨8653, 8781, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_102 :
    pcp017_odBoxOk 4
      ⟨8781, 9037, 512, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_103 :
    pcp017_odBoxOk 4
      ⟨9037, 9293, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_104 :
    pcp017_odBoxOk 4
      ⟨9293, 9549, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_105 :
    pcp017_odBoxOk 4
      ⟨9549, 9805, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_106 :
    pcp017_odBoxOk 4
      ⟨9805, 10061, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_107 :
    pcp017_odBoxOk 4
      ⟨10061, 10317, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_108 :
    pcp017_odBoxOk 4
      ⟨10317, 10573, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_109 :
    pcp017_odBoxOk 4
      ⟨10573, 10829, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_110 :
    pcp017_odBoxOk 4
      ⟨10829, 11085, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_111 :
    pcp017_odBoxOk 4
      ⟨11085, 11341, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_112 :
    pcp017_odBoxOk 4
      ⟨11341, 11597, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_113 :
    pcp017_odBoxOk 4
      ⟨11597, 11853, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_114 :
    pcp017_odBoxOk 4
      ⟨11853, 12109, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_115 :
    pcp017_odBoxOk 4
      ⟨12109, 12365, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_116 :
    pcp017_odBoxOk 4
      ⟨12365, 12621, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_117 :
    pcp017_odBoxOk 4
      ⟨12621, 12877, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_118 :
    pcp017_odBoxOk 4
      ⟨12877, 13133, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_119 :
    pcp017_odBoxOk 4
      ⟨13133, 13389, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_120 :
    pcp017_odBoxOk 4
      ⟨13389, 13901, 512, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_121 :
    pcp017_odBoxOk 4
      ⟨13901, 14413, 512, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_122 :
    pcp017_odBoxOk 4
      ⟨14413, 14925, 512, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_123 :
    pcp017_odBoxOk 4
      ⟨14925, 15437, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_124 :
    pcp017_odBoxOk 4
      ⟨15437, 15949, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_125 :
    pcp017_odBoxOk 4
      ⟨15949, 16461, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_126 :
    pcp017_odBoxOk 4
      ⟨16461, 16973, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_127 :
    pcp017_odBoxOk 4
      ⟨16973, 17485, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_128 :
    pcp017_odBoxOk 4
      ⟨17485, 17997, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_129 :
    pcp017_odBoxOk 4
      ⟨17997, 18509, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_130 :
    pcp017_odBoxOk 4
      ⟨18509, 19021, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_131 :
    pcp017_odBoxOk 4
      ⟨19021, 19533, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_132 :
    pcp017_odBoxOk 4
      ⟨19533, 20045, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_133 :
    pcp017_odBoxOk 4
      ⟨20045, 20557, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_134 :
    pcp017_odBoxOk 4
      ⟨20557, 21069, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_135 :
    pcp017_odBoxOk 4
      ⟨21069, 21581, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_136 :
    pcp017_odBoxOk 4
      ⟨21581, 22093, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_137 :
    pcp017_odBoxOk 4
      ⟨22093, 23117, 512, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_138 :
    pcp017_odBoxOk 4
      ⟨46234, 47693, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od4_s1_139 :
    pcp017_odBoxOk 4
      ⟨47693, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3183, 3185, 512, 48, 12, 1, false⟩, ⟨3185, 3189, 512, 42, 12, 1, false⟩,
   ⟨3189, 3197, 512, 42, 12, 1, false⟩, ⟨3197, 3205, 512, 42, 11, 1, false⟩,
   ⟨3205, 3213, 512, 42, 11, 1, false⟩, ⟨3213, 3229, 512, 42, 13, 1, false⟩,
   ⟨3229, 3245, 512, 42, 11, 1, false⟩, ⟨3245, 3261, 512, 42, 11, 1, false⟩,
   ⟨3261, 3277, 512, 42, 10, 1, false⟩, ⟨3277, 3293, 512, 42, 10, 1, false⟩,
   ⟨3293, 3309, 512, 42, 10, 1, false⟩, ⟨3309, 3325, 512, 42, 9, 1, false⟩,
   ⟨3325, 3341, 512, 42, 9, 1, false⟩, ⟨3341, 3373, 512, 42, 11, 1, false⟩,
   ⟨3373, 3405, 512, 42, 10, 1, false⟩, ⟨3405, 3437, 512, 42, 9, 1, false⟩,
   ⟨3437, 3469, 512, 42, 9, 1, false⟩, ⟨3469, 3501, 512, 42, 9, 1, false⟩,
   ⟨3501, 3533, 512, 42, 9, 1, false⟩, ⟨3533, 3565, 512, 42, 9, 1, false⟩,
   ⟨3565, 3597, 512, 42, 8, 1, false⟩, ⟨3597, 3629, 512, 41, 8, 1, false⟩,
   ⟨3629, 3661, 512, 41, 8, 1, false⟩, ⟨3661, 3693, 512, 41, 8, 1, false⟩,
   ⟨3693, 3725, 512, 41, 8, 1, false⟩, ⟨3725, 3757, 512, 41, 8, 1, false⟩,
   ⟨3757, 3789, 512, 41, 7, 1, false⟩, ⟨3789, 3821, 512, 41, 7, 1, false⟩,
   ⟨3821, 3853, 512, 41, 7, 1, false⟩, ⟨3853, 3885, 512, 41, 7, 1, false⟩,
   ⟨3885, 3917, 512, 41, 7, 1, false⟩, ⟨3917, 3949, 512, 41, 7, 1, false⟩,
   ⟨3949, 3981, 512, 41, 7, 1, false⟩, ⟨3981, 4013, 512, 41, 7, 1, false⟩,
   ⟨4013, 4045, 512, 41, 7, 1, false⟩, ⟨4045, 4109, 512, 41, 11, 1, false⟩,
   ⟨4109, 4173, 512, 40, 10, 1, false⟩, ⟨4173, 4237, 512, 40, 10, 1, false⟩,
   ⟨4237, 4301, 512, 40, 10, 1, false⟩, ⟨4301, 4365, 512, 40, 10, 1, false⟩,
   ⟨4365, 4429, 512, 40, 10, 1, false⟩, ⟨4429, 4493, 512, 40, 10, 1, false⟩,
   ⟨4493, 4557, 512, 40, 10, 1, false⟩, ⟨4557, 4621, 512, 40, 11, 1, false⟩,
   ⟨4621, 4653, 512, 39, 7, 1, false⟩, ⟨4653, 4685, 512, 39, 7, 1, false⟩,
   ⟨4685, 4717, 512, 39, 7, 1, false⟩, ⟨4717, 4749, 512, 39, 7, 1, false⟩,
   ⟨4749, 4781, 512, 39, 7, 1, false⟩, ⟨4781, 4813, 512, 39, 7, 1, false⟩,
   ⟨4813, 4845, 512, 39, 7, 1, false⟩, ⟨4845, 4877, 512, 39, 7, 1, false⟩,
   ⟨4877, 4909, 512, 39, 7, 1, false⟩, ⟨4909, 4941, 512, 39, 7, 1, false⟩,
   ⟨4941, 4973, 512, 39, 7, 1, false⟩, ⟨4973, 5005, 512, 39, 7, 1, false⟩,
   ⟨5005, 5037, 512, 39, 7, 1, false⟩, ⟨5037, 5069, 512, 39, 7, 1, false⟩,
   ⟨5069, 5101, 512, 39, 7, 1, false⟩, ⟨5101, 5133, 512, 39, 7, 1, false⟩]
def pcp017_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5133, 5165, 512, 38, 7, 1, false⟩, ⟨5165, 5197, 512, 38, 7, 1, false⟩,
   ⟨5197, 5229, 512, 38, 7, 1, false⟩, ⟨5229, 5261, 512, 38, 7, 1, false⟩,
   ⟨5261, 5325, 512, 38, 11, 1, false⟩, ⟨5325, 5389, 512, 38, 9, 1, false⟩,
   ⟨5389, 5453, 512, 38, 9, 1, false⟩, ⟨5453, 5517, 512, 38, 8, 1, false⟩,
   ⟨5517, 5581, 512, 38, 8, 1, false⟩, ⟨5581, 5645, 512, 38, 7, 1, false⟩,
   ⟨5645, 5709, 512, 37, 7, 1, false⟩, ⟨5709, 5773, 512, 37, 7, 1, false⟩,
   ⟨5773, 5837, 512, 37, 7, 1, false⟩, ⟨5837, 5901, 512, 37, 7, 1, false⟩,
   ⟨5901, 5965, 512, 37, 7, 1, false⟩, ⟨5965, 6029, 512, 37, 7, 1, false⟩,
   ⟨6029, 6093, 512, 37, 7, 1, false⟩, ⟨6093, 6157, 512, 37, 6, 1, false⟩,
   ⟨6157, 6221, 512, 36, 6, 1, false⟩, ⟨6221, 6285, 512, 36, 6, 1, false⟩,
   ⟨6285, 6349, 512, 36, 6, 1, false⟩, ⟨6349, 6413, 512, 36, 5, 1, false⟩,
   ⟨6413, 6477, 512, 36, 5, 1, false⟩, ⟨6477, 6541, 512, 36, 5, 1, false⟩,
   ⟨6541, 6605, 512, 36, 5, 1, false⟩, ⟨6605, 6733, 512, 36, 9, 1, false⟩,
   ⟨6733, 6861, 512, 35, 7, 1, false⟩, ⟨6861, 6989, 512, 35, 7, 1, false⟩,
   ⟨6989, 7117, 512, 35, 6, 1, false⟩, ⟨7117, 7245, 512, 35, 6, 1, false⟩,
   ⟨7245, 7373, 512, 34, 6, 1, false⟩, ⟨7373, 7501, 512, 34, 5, 1, false⟩,
   ⟨7501, 7629, 512, 34, 5, 1, false⟩, ⟨7629, 7757, 512, 34, 5, 1, false⟩,
   ⟨7757, 7885, 512, 33, 5, 1, false⟩, ⟨7885, 8013, 512, 33, 5, 1, false⟩,
   ⟨8013, 8141, 512, 33, 5, 1, false⟩, ⟨8141, 8269, 512, 33, 5, 1, false⟩,
   ⟨8269, 8397, 512, 32, 5, 1, false⟩, ⟨8397, 8525, 512, 32, 5, 1, false⟩,
   ⟨8525, 8653, 512, 32, 5, 1, false⟩, ⟨8653, 8781, 512, 32, 5, 1, false⟩,
   ⟨8781, 9037, 512, 31, 8, 1, false⟩, ⟨9037, 9293, 512, 31, 6, 1, false⟩,
   ⟨9293, 9549, 512, 30, 6, 1, false⟩, ⟨9549, 9805, 512, 30, 5, 1, false⟩,
   ⟨9805, 10061, 512, 29, 5, 1, false⟩, ⟨10061, 10317, 512, 29, 5, 1, false⟩,
   ⟨10317, 10573, 512, 28, 5, 1, false⟩, ⟨10573, 10829, 512, 28, 5, 1, false⟩,
   ⟨10829, 11085, 512, 27, 5, 1, false⟩, ⟨11085, 11341, 512, 27, 5, 1, false⟩,
   ⟨11341, 11597, 512, 26, 5, 1, false⟩, ⟨11597, 11853, 512, 26, 6, 0, false⟩,
   ⟨11853, 12109, 512, 25, 5, 0, false⟩, ⟨12109, 12365, 512, 25, 5, 0, false⟩,
   ⟨12365, 12621, 512, 24, 5, 0, false⟩, ⟨12621, 12877, 512, 24, 5, 0, false⟩,
   ⟨12877, 13133, 512, 23, 5, 0, false⟩, ⟨13133, 13389, 512, 23, 5, 0, false⟩]
def pcp017_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨13389, 13901, 512, 22, 7, 1, false⟩, ⟨13901, 14413, 512, 21, 6, 1, false⟩,
   ⟨14413, 14925, 512, 20, 5, 1, false⟩, ⟨14925, 15437, 512, 19, 6, 0, false⟩,
   ⟨15437, 15949, 512, 18, 5, 0, false⟩, ⟨15949, 16461, 512, 17, 5, 0, false⟩,
   ⟨16461, 16973, 512, 16, 5, 0, false⟩, ⟨16973, 17485, 512, 15, 5, 0, false⟩,
   ⟨17485, 17997, 512, 14, 5, 0, false⟩, ⟨17997, 18509, 512, 13, 5, 0, false⟩,
   ⟨18509, 19021, 512, 12, 5, 0, false⟩, ⟨19021, 19533, 512, 11, 4, 0, false⟩,
   ⟨19533, 20045, 512, 10, 4, 0, false⟩, ⟨20045, 20557, 512, 9, 4, 0, false⟩,
   ⟨20557, 21069, 512, 8, 4, 0, false⟩, ⟨21069, 21581, 512, 7, 4, 0, false⟩,
   ⟨21581, 22093, 512, 6, 4, 0, false⟩, ⟨22093, 23117, 512, 5, 5, 1, false⟩,
   ⟨46234, 47693, 1024, 3, 3, 0, false⟩, ⟨47693, 49152, 1024, 2, 2, 0, false⟩]
def pcp017_od4_s1_boxes : List OddFastBox :=
  pcp017_od4_s1_boxes_c0 ++ pcp017_od4_s1_boxes_c1 ++ pcp017_od4_s1_boxes_c2
private theorem pcp017_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      5133 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      3183 512 (pcp017_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_59 <|
  hr
private theorem pcp017_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      13389 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      5133 512 (pcp017_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_119 <|
  hr
private theorem pcp017_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      13389 512 pcp017_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od4_s1_139 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 4 48 1 49152 1024
      3183 512 pcp017_od4_s1_boxes = true :=
  pcp017_od4_s1_ok_s0 <|
  pcp017_od4_s1_ok_s1 <|
  pcp017_od4_s1_ok_last

theorem pcp017_od4_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 4
        3183 512 49152 1024) :=
  pcp017_oddSeg 4 3183 512 (by decide) 49152 1024 (by decide)
    pcp017_od4_s1_boxes rfl pcp017_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
