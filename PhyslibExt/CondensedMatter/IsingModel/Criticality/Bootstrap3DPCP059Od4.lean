/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP059Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[651/500,2619/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp059_od4_s0_0 :
    pcp059_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_1 :
    pcp059_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_2 :
    pcp059_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_3 :
    pcp059_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_4 :
    pcp059_odBoxOk 4
      ⟨42, 43, 8, 43, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_5 :
    pcp059_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_6 :
    pcp059_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_7 :
    pcp059_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_8 :
    pcp059_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_9 :
    pcp059_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_10 :
    pcp059_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_11 :
    pcp059_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_12 :
    pcp059_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_13 :
    pcp059_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_14 :
    pcp059_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_15 :
    pcp059_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_16 :
    pcp059_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_17 :
    pcp059_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_18 :
    pcp059_odBoxOk 4
      ⟨380, 381, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_19 :
    pcp059_odBoxOk 4
      ⟨381, 382, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_20 :
    pcp059_odBoxOk 4
      ⟨764, 765, 128, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s0_21 :
    pcp059_odBoxOk 4
      ⟨3060, 3061, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp059_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 16, 4, true⟩, ⟨86, 87, 16, 43, 9, 1, true⟩,
   ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 11, 1, false⟩,
   ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 12, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨380, 381, 64, 43, 13, 1, false⟩,
   ⟨381, 382, 64, 43, 15, 1, false⟩, ⟨764, 765, 128, 43, 15, 2, false⟩,
   ⟨3060, 3061, 512, 49, 17, 2, false⟩]
theorem pcp059_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 4 48 1 3061 512 80 16 pcp059_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od4_s0 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 4
        80 16 3061 512) :=
  pcp059_oddSeg 4 80 16 (by decide) 3061 512 (by decide)
    pcp059_od4_s0_boxes rfl pcp059_od4_s0_ok

theorem pcp059_od4_s1_0 :
    pcp059_odBoxOk 4
      ⟨3109, 3111, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_1 :
    pcp059_odBoxOk 4
      ⟨3111, 3115, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_2 :
    pcp059_odBoxOk 4
      ⟨3115, 3123, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_3 :
    pcp059_odBoxOk 4
      ⟨3123, 3131, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_4 :
    pcp059_odBoxOk 4
      ⟨3131, 3147, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_5 :
    pcp059_odBoxOk 4
      ⟨3147, 3163, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_6 :
    pcp059_odBoxOk 4
      ⟨3163, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_7 :
    pcp059_odBoxOk 4
      ⟨3179, 3195, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_8 :
    pcp059_odBoxOk 4
      ⟨3195, 3227, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_9 :
    pcp059_odBoxOk 4
      ⟨3227, 3259, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_10 :
    pcp059_odBoxOk 4
      ⟨3259, 3291, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_11 :
    pcp059_odBoxOk 4
      ⟨3291, 3323, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_12 :
    pcp059_odBoxOk 4
      ⟨3323, 3355, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_13 :
    pcp059_odBoxOk 4
      ⟨3355, 3387, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_14 :
    pcp059_odBoxOk 4
      ⟨3387, 3451, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_15 :
    pcp059_odBoxOk 4
      ⟨3451, 3515, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_16 :
    pcp059_odBoxOk 4
      ⟨3515, 3579, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_17 :
    pcp059_odBoxOk 4
      ⟨3579, 3643, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_18 :
    pcp059_odBoxOk 4
      ⟨3643, 3707, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_19 :
    pcp059_odBoxOk 4
      ⟨3707, 3771, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_20 :
    pcp059_odBoxOk 4
      ⟨3771, 3835, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_21 :
    pcp059_odBoxOk 4
      ⟨3835, 3899, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_22 :
    pcp059_odBoxOk 4
      ⟨3899, 3963, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_23 :
    pcp059_odBoxOk 4
      ⟨3963, 4091, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_24 :
    pcp059_odBoxOk 4
      ⟨4091, 4219, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_25 :
    pcp059_odBoxOk 4
      ⟨4219, 4347, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_26 :
    pcp059_odBoxOk 4
      ⟨4347, 4475, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_27 :
    pcp059_odBoxOk 4
      ⟨4475, 4603, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_28 :
    pcp059_odBoxOk 4
      ⟨4603, 4731, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_29 :
    pcp059_odBoxOk 4
      ⟨4731, 4859, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_30 :
    pcp059_odBoxOk 4
      ⟨4859, 4987, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_31 :
    pcp059_odBoxOk 4
      ⟨4987, 5115, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_32 :
    pcp059_odBoxOk 4
      ⟨5115, 5243, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_33 :
    pcp059_odBoxOk 4
      ⟨5243, 5371, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_34 :
    pcp059_odBoxOk 4
      ⟨5371, 5499, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_35 :
    pcp059_odBoxOk 4
      ⟨5499, 5627, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_36 :
    pcp059_odBoxOk 4
      ⟨5627, 5755, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_37 :
    pcp059_odBoxOk 4
      ⟨5755, 6011, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_38 :
    pcp059_odBoxOk 4
      ⟨6011, 6267, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_39 :
    pcp059_odBoxOk 4
      ⟨6267, 6523, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_40 :
    pcp059_odBoxOk 4
      ⟨6523, 6779, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_41 :
    pcp059_odBoxOk 4
      ⟨6779, 7035, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_42 :
    pcp059_odBoxOk 4
      ⟨7035, 7291, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_43 :
    pcp059_odBoxOk 4
      ⟨7291, 7547, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_44 :
    pcp059_odBoxOk 4
      ⟨7547, 7803, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_45 :
    pcp059_odBoxOk 4
      ⟨7803, 8059, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_46 :
    pcp059_odBoxOk 4
      ⟨8059, 8315, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_47 :
    pcp059_odBoxOk 4
      ⟨8315, 8827, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_48 :
    pcp059_odBoxOk 4
      ⟨8827, 9339, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_49 :
    pcp059_odBoxOk 4
      ⟨9339, 9851, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_50 :
    pcp059_odBoxOk 4
      ⟨9851, 10363, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_51 :
    pcp059_odBoxOk 4
      ⟨10363, 10875, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_52 :
    pcp059_odBoxOk 4
      ⟨10875, 11387, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_53 :
    pcp059_odBoxOk 4
      ⟨11387, 11899, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_54 :
    pcp059_odBoxOk 4
      ⟨11899, 12411, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_55 :
    pcp059_odBoxOk 4
      ⟨12411, 13435, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_56 :
    pcp059_odBoxOk 4
      ⟨13435, 14459, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_57 :
    pcp059_odBoxOk 4
      ⟨14459, 15483, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_58 :
    pcp059_odBoxOk 4
      ⟨15483, 16507, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_59 :
    pcp059_odBoxOk 4
      ⟨16507, 17531, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_60 :
    pcp059_odBoxOk 4
      ⟨17531, 18555, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_61 :
    pcp059_odBoxOk 4
      ⟨18555, 19579, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_62 :
    pcp059_odBoxOk 4
      ⟨19579, 20603, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_63 :
    pcp059_odBoxOk 4
      ⟨20603, 22651, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od4_s1_64 :
    pcp059_odBoxOk 4
      ⟨22651, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp059_od4_s1_boxes : List OddFastBox :=
  [⟨3109, 3111, 512, 48, 17, 2, false⟩, ⟨3111, 3115, 512, 42, 15, 1, false⟩,
   ⟨3115, 3123, 512, 42, 14, 1, false⟩, ⟨3123, 3131, 512, 42, 13, 1, false⟩,
   ⟨3131, 3147, 512, 42, 14, 1, false⟩, ⟨3147, 3163, 512, 42, 11, 1, false⟩,
   ⟨3163, 3179, 512, 42, 11, 1, false⟩, ⟨3179, 3195, 512, 42, 10, 1, false⟩,
   ⟨3195, 3227, 512, 42, 12, 1, false⟩, ⟨3227, 3259, 512, 42, 10, 1, false⟩,
   ⟨3259, 3291, 512, 42, 10, 1, false⟩, ⟨3291, 3323, 512, 42, 9, 1, false⟩,
   ⟨3323, 3355, 512, 42, 9, 1, false⟩, ⟨3355, 3387, 512, 42, 9, 1, false⟩,
   ⟨3387, 3451, 512, 42, 11, 1, false⟩, ⟨3451, 3515, 512, 42, 9, 1, false⟩,
   ⟨3515, 3579, 512, 42, 9, 1, false⟩, ⟨3579, 3643, 512, 42, 8, 1, false⟩,
   ⟨3643, 3707, 512, 41, 8, 1, false⟩, ⟨3707, 3771, 512, 41, 7, 1, false⟩,
   ⟨3771, 3835, 512, 41, 7, 1, false⟩, ⟨3835, 3899, 512, 41, 7, 1, false⟩,
   ⟨3899, 3963, 512, 41, 7, 1, false⟩, ⟨3963, 4091, 512, 41, 10, 1, false⟩,
   ⟨4091, 4219, 512, 41, 8, 1, false⟩, ⟨4219, 4347, 512, 40, 8, 1, false⟩,
   ⟨4347, 4475, 512, 40, 7, 1, false⟩, ⟨4475, 4603, 512, 40, 7, 1, false⟩,
   ⟨4603, 4731, 512, 40, 7, 1, false⟩, ⟨4731, 4859, 512, 39, 7, 1, false⟩,
   ⟨4859, 4987, 512, 39, 6, 1, false⟩, ⟨4987, 5115, 512, 39, 6, 1, false⟩,
   ⟨5115, 5243, 512, 39, 6, 1, false⟩, ⟨5243, 5371, 512, 38, 6, 1, false⟩,
   ⟨5371, 5499, 512, 38, 6, 1, false⟩, ⟨5499, 5627, 512, 38, 5, 1, false⟩,
   ⟨5627, 5755, 512, 38, 5, 1, false⟩, ⟨5755, 6011, 512, 37, 8, 1, false⟩,
   ⟨6011, 6267, 512, 37, 7, 1, false⟩, ⟨6267, 6523, 512, 36, 6, 1, false⟩,
   ⟨6523, 6779, 512, 36, 6, 1, false⟩, ⟨6779, 7035, 512, 35, 6, 1, false⟩,
   ⟨7035, 7291, 512, 35, 5, 1, false⟩, ⟨7291, 7547, 512, 34, 5, 1, false⟩,
   ⟨7547, 7803, 512, 34, 5, 1, false⟩, ⟨7803, 8059, 512, 33, 5, 1, false⟩,
   ⟨8059, 8315, 512, 33, 5, 1, false⟩, ⟨8315, 8827, 512, 32, 7, 1, false⟩,
   ⟨8827, 9339, 512, 31, 6, 1, false⟩, ⟨9339, 9851, 512, 30, 5, 1, false⟩,
   ⟨9851, 10363, 512, 29, 6, 0, false⟩, ⟨10363, 10875, 512, 28, 6, 0, false⟩,
   ⟨10875, 11387, 512, 27, 5, 0, false⟩, ⟨11387, 11899, 512, 26, 5, 0, false⟩,
   ⟨11899, 12411, 512, 25, 4, 0, false⟩, ⟨12411, 13435, 512, 24, 6, 1, false⟩,
   ⟨13435, 14459, 512, 22, 6, 0, false⟩, ⟨14459, 15483, 512, 20, 5, 0, false⟩,
   ⟨15483, 16507, 512, 18, 5, 0, false⟩, ⟨16507, 17531, 512, 16, 5, 0, false⟩,
   ⟨17531, 18555, 512, 14, 4, 0, false⟩, ⟨18555, 19579, 512, 12, 4, 0, false⟩,
   ⟨19579, 20603, 512, 10, 4, 0, false⟩, ⟨20603, 22651, 512, 8, 6, 0, false⟩,
   ⟨22651, 24576, 512, 4, 4, 0, false⟩]
theorem pcp059_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 4 48 1 24576 512 3109 512 pcp059_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od4_s1_64 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od4_s1 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 4
        3109 512 24576 512) :=
  pcp059_oddSeg 4 3109 512 (by decide) 24576 512 (by decide)
    pcp059_od4_s1_boxes rfl pcp059_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
