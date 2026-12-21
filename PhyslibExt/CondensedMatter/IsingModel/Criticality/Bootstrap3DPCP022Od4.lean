/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od4_s0_0 :
    pcp022_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_1 :
    pcp022_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_2 :
    pcp022_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_3 :
    pcp022_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_4 :
    pcp022_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_5 :
    pcp022_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_6 :
    pcp022_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_7 :
    pcp022_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_8 :
    pcp022_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_9 :
    pcp022_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_10 :
    pcp022_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_11 :
    pcp022_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_12 :
    pcp022_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_13 :
    pcp022_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_14 :
    pcp022_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_15 :
    pcp022_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_16 :
    pcp022_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_17 :
    pcp022_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_18 :
    pcp022_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_19 :
    pcp022_odBoxOk 4
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_20 :
    pcp022_odBoxOk 4
      ⟨1522, 1523, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s0_21 :
    pcp022_odBoxOk 4
      ⟨3046, 3047, 512, 49, 19, 1, false⟩ = true := by
  decide +kernel
def pcp022_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 9, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 12, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨760, 761, 128, 43, 13, 1, false⟩,
   ⟨1522, 1523, 256, 49, 13, 1, false⟩, ⟨3046, 3047, 512, 49, 19, 1, false⟩]
theorem pcp022_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 3047 512 80 16 pcp022_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od4_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 4
        80 16 3047 512) :=
  pcp022_oddSeg 4 80 16 (by decide) 3047 512 (by decide)
    pcp022_od4_s0_boxes rfl pcp022_od4_s0_ok

theorem pcp022_od4_s1_0 :
    pcp022_odBoxOk 4
      ⟨3239, 3241, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_1 :
    pcp022_odBoxOk 4
      ⟨3241, 3245, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_2 :
    pcp022_odBoxOk 4
      ⟨3245, 3253, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_3 :
    pcp022_odBoxOk 4
      ⟨3253, 3261, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_4 :
    pcp022_odBoxOk 4
      ⟨3261, 3277, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_5 :
    pcp022_odBoxOk 4
      ⟨3277, 3293, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_6 :
    pcp022_odBoxOk 4
      ⟨3293, 3309, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_7 :
    pcp022_odBoxOk 4
      ⟨3309, 3325, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_8 :
    pcp022_odBoxOk 4
      ⟨3325, 3341, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_9 :
    pcp022_odBoxOk 4
      ⟨3341, 3357, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_10 :
    pcp022_odBoxOk 4
      ⟨3357, 3389, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_11 :
    pcp022_odBoxOk 4
      ⟨3389, 3421, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_12 :
    pcp022_odBoxOk 4
      ⟨3421, 3453, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_13 :
    pcp022_odBoxOk 4
      ⟨3453, 3485, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_14 :
    pcp022_odBoxOk 4
      ⟨3485, 3517, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_15 :
    pcp022_odBoxOk 4
      ⟨3517, 3549, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_16 :
    pcp022_odBoxOk 4
      ⟨3549, 3581, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_17 :
    pcp022_odBoxOk 4
      ⟨3581, 3613, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_18 :
    pcp022_odBoxOk 4
      ⟨3613, 3645, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_19 :
    pcp022_odBoxOk 4
      ⟨3645, 3677, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_20 :
    pcp022_odBoxOk 4
      ⟨3677, 3709, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_21 :
    pcp022_odBoxOk 4
      ⟨3709, 3741, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_22 :
    pcp022_odBoxOk 4
      ⟨3741, 3773, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_23 :
    pcp022_odBoxOk 4
      ⟨3773, 3805, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_24 :
    pcp022_odBoxOk 4
      ⟨3805, 3837, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_25 :
    pcp022_odBoxOk 4
      ⟨3837, 3869, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_26 :
    pcp022_odBoxOk 4
      ⟨3869, 3901, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_27 :
    pcp022_odBoxOk 4
      ⟨3901, 3933, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_28 :
    pcp022_odBoxOk 4
      ⟨3933, 3965, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_29 :
    pcp022_odBoxOk 4
      ⟨3965, 3997, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_30 :
    pcp022_odBoxOk 4
      ⟨3997, 4061, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_31 :
    pcp022_odBoxOk 4
      ⟨4061, 4125, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_32 :
    pcp022_odBoxOk 4
      ⟨4125, 4189, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_33 :
    pcp022_odBoxOk 4
      ⟨4189, 4253, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_34 :
    pcp022_odBoxOk 4
      ⟨4253, 4317, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_35 :
    pcp022_odBoxOk 4
      ⟨4317, 4381, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_36 :
    pcp022_odBoxOk 4
      ⟨4381, 4445, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_37 :
    pcp022_odBoxOk 4
      ⟨4445, 4509, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_38 :
    pcp022_odBoxOk 4
      ⟨4509, 4573, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_39 :
    pcp022_odBoxOk 4
      ⟨4573, 4637, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_40 :
    pcp022_odBoxOk 4
      ⟨4637, 4701, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_41 :
    pcp022_odBoxOk 4
      ⟨4701, 4765, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_42 :
    pcp022_odBoxOk 4
      ⟨4765, 4829, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_43 :
    pcp022_odBoxOk 4
      ⟨4829, 4893, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_44 :
    pcp022_odBoxOk 4
      ⟨4893, 4957, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_45 :
    pcp022_odBoxOk 4
      ⟨4957, 5021, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_46 :
    pcp022_odBoxOk 4
      ⟨5021, 5085, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_47 :
    pcp022_odBoxOk 4
      ⟨5085, 5149, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_48 :
    pcp022_odBoxOk 4
      ⟨5149, 5213, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_49 :
    pcp022_odBoxOk 4
      ⟨5213, 5277, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_50 :
    pcp022_odBoxOk 4
      ⟨5277, 5341, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_51 :
    pcp022_odBoxOk 4
      ⟨5341, 5405, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_52 :
    pcp022_odBoxOk 4
      ⟨5405, 5469, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_53 :
    pcp022_odBoxOk 4
      ⟨5469, 5533, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_54 :
    pcp022_odBoxOk 4
      ⟨5533, 5597, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_55 :
    pcp022_odBoxOk 4
      ⟨5597, 5661, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_56 :
    pcp022_odBoxOk 4
      ⟨5661, 5725, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_57 :
    pcp022_odBoxOk 4
      ⟨5725, 5789, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_58 :
    pcp022_odBoxOk 4
      ⟨5789, 5853, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_59 :
    pcp022_odBoxOk 4
      ⟨5853, 5917, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_60 :
    pcp022_odBoxOk 4
      ⟨5917, 5981, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_61 :
    pcp022_odBoxOk 4
      ⟨5981, 6045, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_62 :
    pcp022_odBoxOk 4
      ⟨6045, 6109, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_63 :
    pcp022_odBoxOk 4
      ⟨6109, 6173, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_64 :
    pcp022_odBoxOk 4
      ⟨6173, 6237, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_65 :
    pcp022_odBoxOk 4
      ⟨6237, 6301, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_66 :
    pcp022_odBoxOk 4
      ⟨6301, 6365, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_67 :
    pcp022_odBoxOk 4
      ⟨6365, 6429, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_68 :
    pcp022_odBoxOk 4
      ⟨6429, 6493, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_69 :
    pcp022_odBoxOk 4
      ⟨6493, 6557, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_70 :
    pcp022_odBoxOk 4
      ⟨6557, 6685, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_71 :
    pcp022_odBoxOk 4
      ⟨6685, 6813, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_72 :
    pcp022_odBoxOk 4
      ⟨6813, 6941, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_73 :
    pcp022_odBoxOk 4
      ⟨6941, 7069, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_74 :
    pcp022_odBoxOk 4
      ⟨7069, 7197, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_75 :
    pcp022_odBoxOk 4
      ⟨7197, 7325, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_76 :
    pcp022_odBoxOk 4
      ⟨7325, 7453, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_77 :
    pcp022_odBoxOk 4
      ⟨7453, 7581, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_78 :
    pcp022_odBoxOk 4
      ⟨7581, 7709, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_79 :
    pcp022_odBoxOk 4
      ⟨7709, 7837, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_80 :
    pcp022_odBoxOk 4
      ⟨7837, 7965, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_81 :
    pcp022_odBoxOk 4
      ⟨7965, 8093, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_82 :
    pcp022_odBoxOk 4
      ⟨8093, 8221, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_83 :
    pcp022_odBoxOk 4
      ⟨8221, 8349, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_84 :
    pcp022_odBoxOk 4
      ⟨8349, 8477, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_85 :
    pcp022_odBoxOk 4
      ⟨8477, 8605, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_86 :
    pcp022_odBoxOk 4
      ⟨8605, 8733, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_87 :
    pcp022_odBoxOk 4
      ⟨8733, 8989, 512, 31, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_88 :
    pcp022_odBoxOk 4
      ⟨8989, 9245, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_89 :
    pcp022_odBoxOk 4
      ⟨9245, 9501, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_90 :
    pcp022_odBoxOk 4
      ⟨9501, 9757, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_91 :
    pcp022_odBoxOk 4
      ⟨9757, 10013, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_92 :
    pcp022_odBoxOk 4
      ⟨10013, 10269, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_93 :
    pcp022_odBoxOk 4
      ⟨10269, 10525, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_94 :
    pcp022_odBoxOk 4
      ⟨10525, 10781, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_95 :
    pcp022_odBoxOk 4
      ⟨10781, 11037, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_96 :
    pcp022_odBoxOk 4
      ⟨11037, 11293, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_97 :
    pcp022_odBoxOk 4
      ⟨11293, 11549, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_98 :
    pcp022_odBoxOk 4
      ⟨11549, 11805, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_99 :
    pcp022_odBoxOk 4
      ⟨11805, 12061, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_100 :
    pcp022_odBoxOk 4
      ⟨12061, 12317, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_101 :
    pcp022_odBoxOk 4
      ⟨12317, 12573, 512, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_102 :
    pcp022_odBoxOk 4
      ⟨12573, 12829, 512, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_103 :
    pcp022_odBoxOk 4
      ⟨12829, 13085, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_104 :
    pcp022_odBoxOk 4
      ⟨13085, 13597, 512, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_105 :
    pcp022_odBoxOk 4
      ⟨13597, 14109, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_106 :
    pcp022_odBoxOk 4
      ⟨14109, 14621, 512, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_107 :
    pcp022_odBoxOk 4
      ⟨14621, 15133, 512, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_108 :
    pcp022_odBoxOk 4
      ⟨15133, 15645, 512, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_109 :
    pcp022_odBoxOk 4
      ⟨15645, 16157, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_110 :
    pcp022_odBoxOk 4
      ⟨16157, 16669, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_111 :
    pcp022_odBoxOk 4
      ⟨16669, 17181, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_112 :
    pcp022_odBoxOk 4
      ⟨17181, 17693, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_113 :
    pcp022_odBoxOk 4
      ⟨17693, 18205, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_114 :
    pcp022_odBoxOk 4
      ⟨18205, 18717, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_115 :
    pcp022_odBoxOk 4
      ⟨18717, 19229, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_116 :
    pcp022_odBoxOk 4
      ⟨19229, 19741, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_117 :
    pcp022_odBoxOk 4
      ⟨19741, 20253, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_118 :
    pcp022_odBoxOk 4
      ⟨20253, 20765, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_119 :
    pcp022_odBoxOk 4
      ⟨20765, 21277, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_120 :
    pcp022_odBoxOk 4
      ⟨21277, 21789, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_121 :
    pcp022_odBoxOk 4
      ⟨21789, 22813, 512, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_122 :
    pcp022_odBoxOk 4
      ⟨45626, 47389, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od4_s1_123 :
    pcp022_odBoxOk 4
      ⟨47389, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3239, 3241, 512, 48, 13, 1, false⟩, ⟨3241, 3245, 512, 42, 12, 1, false⟩,
   ⟨3245, 3253, 512, 42, 12, 1, false⟩, ⟨3253, 3261, 512, 42, 11, 1, false⟩,
   ⟨3261, 3277, 512, 42, 12, 1, false⟩, ⟨3277, 3293, 512, 42, 11, 1, false⟩,
   ⟨3293, 3309, 512, 42, 10, 1, false⟩, ⟨3309, 3325, 512, 42, 10, 1, false⟩,
   ⟨3325, 3341, 512, 42, 9, 1, false⟩, ⟨3341, 3357, 512, 42, 9, 1, false⟩,
   ⟨3357, 3389, 512, 42, 13, 1, false⟩, ⟨3389, 3421, 512, 42, 10, 1, false⟩,
   ⟨3421, 3453, 512, 42, 9, 1, false⟩, ⟨3453, 3485, 512, 42, 9, 1, false⟩,
   ⟨3485, 3517, 512, 42, 9, 1, false⟩, ⟨3517, 3549, 512, 42, 9, 1, false⟩,
   ⟨3549, 3581, 512, 42, 9, 1, false⟩, ⟨3581, 3613, 512, 42, 8, 1, false⟩,
   ⟨3613, 3645, 512, 41, 8, 1, false⟩, ⟨3645, 3677, 512, 41, 8, 1, false⟩,
   ⟨3677, 3709, 512, 41, 7, 1, false⟩, ⟨3709, 3741, 512, 41, 7, 1, false⟩,
   ⟨3741, 3773, 512, 41, 7, 1, false⟩, ⟨3773, 3805, 512, 41, 7, 1, false⟩,
   ⟨3805, 3837, 512, 41, 7, 1, false⟩, ⟨3837, 3869, 512, 41, 7, 1, false⟩,
   ⟨3869, 3901, 512, 41, 7, 1, false⟩, ⟨3901, 3933, 512, 41, 7, 1, false⟩,
   ⟨3933, 3965, 512, 41, 7, 1, false⟩, ⟨3965, 3997, 512, 41, 7, 1, false⟩,
   ⟨3997, 4061, 512, 41, 11, 1, false⟩, ⟨4061, 4125, 512, 41, 9, 1, false⟩,
   ⟨4125, 4189, 512, 40, 9, 1, false⟩, ⟨4189, 4253, 512, 40, 9, 1, false⟩,
   ⟨4253, 4317, 512, 40, 9, 1, false⟩, ⟨4317, 4381, 512, 40, 9, 1, false⟩,
   ⟨4381, 4445, 512, 40, 9, 1, false⟩, ⟨4445, 4509, 512, 40, 9, 1, false⟩,
   ⟨4509, 4573, 512, 40, 9, 1, false⟩, ⟨4573, 4637, 512, 40, 9, 1, false⟩,
   ⟨4637, 4701, 512, 39, 9, 1, false⟩, ⟨4701, 4765, 512, 39, 9, 1, false⟩,
   ⟨4765, 4829, 512, 39, 8, 1, false⟩, ⟨4829, 4893, 512, 39, 8, 1, false⟩,
   ⟨4893, 4957, 512, 39, 8, 1, false⟩, ⟨4957, 5021, 512, 39, 8, 1, false⟩,
   ⟨5021, 5085, 512, 39, 8, 1, false⟩, ⟨5085, 5149, 512, 39, 7, 1, false⟩,
   ⟨5149, 5213, 512, 38, 7, 1, false⟩, ⟨5213, 5277, 512, 38, 7, 1, false⟩,
   ⟨5277, 5341, 512, 38, 7, 1, false⟩, ⟨5341, 5405, 512, 38, 7, 1, false⟩,
   ⟨5405, 5469, 512, 38, 7, 1, false⟩, ⟨5469, 5533, 512, 38, 7, 1, false⟩,
   ⟨5533, 5597, 512, 38, 7, 1, false⟩, ⟨5597, 5661, 512, 38, 7, 1, false⟩,
   ⟨5661, 5725, 512, 37, 7, 1, false⟩, ⟨5725, 5789, 512, 37, 7, 1, false⟩,
   ⟨5789, 5853, 512, 37, 7, 1, false⟩, ⟨5853, 5917, 512, 37, 7, 1, false⟩]
def pcp022_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5917, 5981, 512, 37, 6, 1, false⟩, ⟨5981, 6045, 512, 37, 6, 1, false⟩,
   ⟨6045, 6109, 512, 37, 6, 1, false⟩, ⟨6109, 6173, 512, 37, 5, 1, false⟩,
   ⟨6173, 6237, 512, 36, 5, 1, false⟩, ⟨6237, 6301, 512, 36, 5, 1, false⟩,
   ⟨6301, 6365, 512, 36, 5, 1, false⟩, ⟨6365, 6429, 512, 36, 5, 1, false⟩,
   ⟨6429, 6493, 512, 36, 5, 1, false⟩, ⟨6493, 6557, 512, 36, 5, 1, false⟩,
   ⟨6557, 6685, 512, 36, 7, 1, false⟩, ⟨6685, 6813, 512, 35, 7, 1, false⟩,
   ⟨6813, 6941, 512, 35, 7, 1, false⟩, ⟨6941, 7069, 512, 35, 6, 1, false⟩,
   ⟨7069, 7197, 512, 35, 6, 1, false⟩, ⟨7197, 7325, 512, 34, 5, 1, false⟩,
   ⟨7325, 7453, 512, 34, 5, 1, false⟩, ⟨7453, 7581, 512, 34, 5, 1, false⟩,
   ⟨7581, 7709, 512, 34, 5, 1, false⟩, ⟨7709, 7837, 512, 33, 5, 1, false⟩,
   ⟨7837, 7965, 512, 33, 5, 1, false⟩, ⟨7965, 8093, 512, 33, 5, 1, false⟩,
   ⟨8093, 8221, 512, 33, 5, 1, false⟩, ⟨8221, 8349, 512, 32, 5, 1, false⟩,
   ⟨8349, 8477, 512, 32, 5, 1, false⟩, ⟨8477, 8605, 512, 32, 5, 1, false⟩,
   ⟨8605, 8733, 512, 32, 5, 1, false⟩, ⟨8733, 8989, 512, 31, 9, 1, false⟩,
   ⟨8989, 9245, 512, 31, 6, 1, false⟩, ⟨9245, 9501, 512, 30, 5, 1, false⟩,
   ⟨9501, 9757, 512, 30, 5, 1, false⟩, ⟨9757, 10013, 512, 29, 5, 1, false⟩,
   ⟨10013, 10269, 512, 29, 5, 1, false⟩, ⟨10269, 10525, 512, 28, 5, 1, false⟩,
   ⟨10525, 10781, 512, 28, 5, 1, false⟩, ⟨10781, 11037, 512, 27, 5, 1, false⟩,
   ⟨11037, 11293, 512, 27, 5, 1, false⟩, ⟨11293, 11549, 512, 26, 5, 1, false⟩,
   ⟨11549, 11805, 512, 26, 5, 1, false⟩, ⟨11805, 12061, 512, 25, 4, 1, false⟩,
   ⟨12061, 12317, 512, 25, 4, 1, false⟩, ⟨12317, 12573, 512, 24, 4, 1, false⟩,
   ⟨12573, 12829, 512, 24, 4, 1, false⟩, ⟨12829, 13085, 512, 23, 6, 0, false⟩,
   ⟨13085, 13597, 512, 23, 7, 1, false⟩, ⟨13597, 14109, 512, 22, 5, 1, false⟩,
   ⟨14109, 14621, 512, 21, 5, 1, false⟩, ⟨14621, 15133, 512, 20, 5, 1, false⟩,
   ⟨15133, 15645, 512, 19, 8, 0, false⟩, ⟨15645, 16157, 512, 18, 5, 0, false⟩,
   ⟨16157, 16669, 512, 17, 5, 0, false⟩, ⟨16669, 17181, 512, 16, 5, 0, false⟩,
   ⟨17181, 17693, 512, 15, 5, 0, false⟩, ⟨17693, 18205, 512, 14, 5, 0, false⟩,
   ⟨18205, 18717, 512, 13, 5, 0, false⟩, ⟨18717, 19229, 512, 12, 5, 0, false⟩,
   ⟨19229, 19741, 512, 11, 4, 0, false⟩, ⟨19741, 20253, 512, 10, 4, 0, false⟩,
   ⟨20253, 20765, 512, 9, 4, 0, false⟩, ⟨20765, 21277, 512, 8, 4, 0, false⟩]
def pcp022_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨21277, 21789, 512, 7, 4, 0, false⟩, ⟨21789, 22813, 512, 6, 5, 1, false⟩,
   ⟨45626, 47389, 1024, 4, 3, 0, false⟩, ⟨47389, 49152, 1024, 2, 2, 0, false⟩]
def pcp022_od4_s1_boxes : List OddFastBox :=
  pcp022_od4_s1_boxes_c0 ++ pcp022_od4_s1_boxes_c1 ++ pcp022_od4_s1_boxes_c2
private theorem pcp022_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      5917 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      3239 512 (pcp022_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_59 <|
  hr
private theorem pcp022_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      21277 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      5917 512 (pcp022_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_119 <|
  hr
private theorem pcp022_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      21277 512 pcp022_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od4_s1_123 <|
  checkOddSegFast_nil (by decide)
theorem pcp022_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 4 48 1 49152 1024
      3239 512 pcp022_od4_s1_boxes = true :=
  pcp022_od4_s1_ok_s0 <|
  pcp022_od4_s1_ok_s1 <|
  pcp022_od4_s1_ok_last

theorem pcp022_od4_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 4
        3239 512 49152 1024) :=
  pcp022_oddSeg 4 3239 512 (by decide) 49152 1024 (by decide)
    pcp022_od4_s1_boxes rfl pcp022_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
