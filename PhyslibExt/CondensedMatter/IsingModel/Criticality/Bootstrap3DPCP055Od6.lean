/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Odd Continuum Chunk 6 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_od6_s0_0 :
    pcp055_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_1 :
    pcp055_odBoxOk 6
      ⟨226, 227, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_2 :
    pcp055_odBoxOk 6
      ⟨227, 228, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_3 :
    pcp055_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_4 :
    pcp055_odBoxOk 6
      ⟨229, 230, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_5 :
    pcp055_odBoxOk 6
      ⟨460, 461, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_6 :
    pcp055_odBoxOk 6
      ⟨461, 462, 64, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_7 :
    pcp055_odBoxOk 6
      ⟨924, 925, 128, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s0_8 :
    pcp055_odBoxOk 6
      ⟨3700, 3701, 512, 47, 20, 5, true⟩ = true := by
  decide +kernel
def pcp055_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨226, 227, 32, 41, 10, 1, true⟩,
   ⟨227, 228, 32, 41, 11, 1, true⟩, ⟨228, 229, 32, 41, 11, 1, true⟩,
   ⟨229, 230, 32, 41, 13, 1, true⟩, ⟨460, 461, 64, 41, 13, 1, true⟩,
   ⟨461, 462, 64, 41, 13, 4, true⟩, ⟨924, 925, 128, 41, 15, 4, true⟩,
   ⟨3700, 3701, 512, 47, 20, 5, true⟩]
theorem pcp055_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 6 48 1 3701 512 112 16 pcp055_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od6_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 6
        112 16 3701 512) :=
  pcp055_oddSeg 6 112 16 (by decide) 3701 512 (by decide)
    pcp055_od6_s0_boxes rfl pcp055_od6_s0_ok

theorem pcp055_od6_s1_0 :
    pcp055_odBoxOk 6
      ⟨3781, 3783, 512, 47, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_1 :
    pcp055_odBoxOk 6
      ⟨3783, 3787, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_2 :
    pcp055_odBoxOk 6
      ⟨3787, 3795, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_3 :
    pcp055_odBoxOk 6
      ⟨3795, 3811, 512, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_4 :
    pcp055_odBoxOk 6
      ⟨3811, 3827, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_5 :
    pcp055_odBoxOk 6
      ⟨3827, 3843, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_6 :
    pcp055_odBoxOk 6
      ⟨3843, 3859, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_7 :
    pcp055_odBoxOk 6
      ⟨3859, 3875, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_8 :
    pcp055_odBoxOk 6
      ⟨3875, 3891, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_9 :
    pcp055_odBoxOk 6
      ⟨3891, 3923, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_10 :
    pcp055_odBoxOk 6
      ⟨3923, 3955, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_11 :
    pcp055_odBoxOk 6
      ⟨3955, 3987, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_12 :
    pcp055_odBoxOk 6
      ⟨3987, 4019, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_13 :
    pcp055_odBoxOk 6
      ⟨4019, 4051, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_14 :
    pcp055_odBoxOk 6
      ⟨4051, 4083, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_15 :
    pcp055_odBoxOk 6
      ⟨4083, 4147, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_16 :
    pcp055_odBoxOk 6
      ⟨4147, 4211, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_17 :
    pcp055_odBoxOk 6
      ⟨4211, 4275, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_18 :
    pcp055_odBoxOk 6
      ⟨4275, 4339, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_19 :
    pcp055_odBoxOk 6
      ⟨4339, 4403, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_20 :
    pcp055_odBoxOk 6
      ⟨4403, 4467, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_21 :
    pcp055_odBoxOk 6
      ⟨4467, 4531, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_22 :
    pcp055_odBoxOk 6
      ⟨4531, 4659, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_23 :
    pcp055_odBoxOk 6
      ⟨4659, 4787, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_24 :
    pcp055_odBoxOk 6
      ⟨4787, 4915, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_25 :
    pcp055_odBoxOk 6
      ⟨4915, 5043, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_26 :
    pcp055_odBoxOk 6
      ⟨5043, 5171, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_27 :
    pcp055_odBoxOk 6
      ⟨5171, 5299, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_28 :
    pcp055_odBoxOk 6
      ⟨5299, 5427, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_29 :
    pcp055_odBoxOk 6
      ⟨5427, 5555, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_30 :
    pcp055_odBoxOk 6
      ⟨5555, 5811, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_31 :
    pcp055_odBoxOk 6
      ⟨5811, 6067, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_32 :
    pcp055_odBoxOk 6
      ⟨6067, 6323, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_33 :
    pcp055_odBoxOk 6
      ⟨6323, 6579, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_34 :
    pcp055_odBoxOk 6
      ⟨6579, 6835, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_35 :
    pcp055_odBoxOk 6
      ⟨6835, 7091, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_36 :
    pcp055_odBoxOk 6
      ⟨7091, 7347, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_37 :
    pcp055_odBoxOk 6
      ⟨7347, 7859, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_38 :
    pcp055_odBoxOk 6
      ⟨7859, 8371, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_39 :
    pcp055_odBoxOk 6
      ⟨8371, 8883, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_40 :
    pcp055_odBoxOk 6
      ⟨8883, 9395, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_41 :
    pcp055_odBoxOk 6
      ⟨9395, 9907, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_42 :
    pcp055_odBoxOk 6
      ⟨9907, 10419, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_43 :
    pcp055_odBoxOk 6
      ⟨10419, 10931, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_44 :
    pcp055_odBoxOk 6
      ⟨10931, 11955, 512, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_45 :
    pcp055_odBoxOk 6
      ⟨11955, 12979, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_46 :
    pcp055_odBoxOk 6
      ⟨12979, 14003, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_47 :
    pcp055_odBoxOk 6
      ⟨14003, 15027, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_48 :
    pcp055_odBoxOk 6
      ⟨15027, 16051, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_49 :
    pcp055_odBoxOk 6
      ⟨16051, 17075, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_50 :
    pcp055_odBoxOk 6
      ⟨17075, 18099, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_51 :
    pcp055_odBoxOk 6
      ⟨18099, 20147, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_52 :
    pcp055_odBoxOk 6
      ⟨20147, 22195, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_53 :
    pcp055_odBoxOk 6
      ⟨22195, 24243, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od6_s1_54 :
    pcp055_odBoxOk 6
      ⟨24243, 24576, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp055_od6_s1_boxes : List OddFastBox :=
  [⟨3781, 3783, 512, 47, 12, 4, true⟩, ⟨3783, 3787, 512, 41, 14, 1, true⟩,
   ⟨3787, 3795, 512, 41, 13, 1, true⟩, ⟨3795, 3811, 512, 41, 14, 4, true⟩,
   ⟨3811, 3827, 512, 41, 12, 1, true⟩, ⟨3827, 3843, 512, 41, 11, 1, true⟩,
   ⟨3843, 3859, 512, 41, 11, 1, false⟩, ⟨3859, 3875, 512, 41, 10, 1, false⟩,
   ⟨3875, 3891, 512, 41, 10, 1, false⟩, ⟨3891, 3923, 512, 41, 11, 1, false⟩,
   ⟨3923, 3955, 512, 41, 10, 1, false⟩, ⟨3955, 3987, 512, 41, 9, 1, false⟩,
   ⟨3987, 4019, 512, 41, 9, 1, false⟩, ⟨4019, 4051, 512, 41, 9, 1, false⟩,
   ⟨4051, 4083, 512, 41, 8, 1, false⟩, ⟨4083, 4147, 512, 41, 10, 1, false⟩,
   ⟨4147, 4211, 512, 40, 9, 1, false⟩, ⟨4211, 4275, 512, 40, 8, 1, false⟩,
   ⟨4275, 4339, 512, 40, 8, 1, false⟩, ⟨4339, 4403, 512, 40, 7, 1, false⟩,
   ⟨4403, 4467, 512, 40, 7, 1, false⟩, ⟨4467, 4531, 512, 40, 7, 1, false⟩,
   ⟨4531, 4659, 512, 40, 10, 1, false⟩, ⟨4659, 4787, 512, 39, 8, 1, false⟩,
   ⟨4787, 4915, 512, 39, 7, 1, false⟩, ⟨4915, 5043, 512, 39, 7, 1, false⟩,
   ⟨5043, 5171, 512, 39, 7, 1, false⟩, ⟨5171, 5299, 512, 38, 6, 1, false⟩,
   ⟨5299, 5427, 512, 38, 6, 1, false⟩, ⟨5427, 5555, 512, 38, 6, 1, false⟩,
   ⟨5555, 5811, 512, 38, 8, 1, false⟩, ⟨5811, 6067, 512, 37, 7, 1, false⟩,
   ⟨6067, 6323, 512, 37, 6, 1, false⟩, ⟨6323, 6579, 512, 36, 6, 1, false⟩,
   ⟨6579, 6835, 512, 36, 6, 1, false⟩, ⟨6835, 7091, 512, 35, 5, 1, false⟩,
   ⟨7091, 7347, 512, 35, 5, 1, false⟩, ⟨7347, 7859, 512, 34, 8, 1, false⟩,
   ⟨7859, 8371, 512, 33, 6, 1, false⟩, ⟨8371, 8883, 512, 32, 6, 1, false⟩,
   ⟨8883, 9395, 512, 31, 5, 1, false⟩, ⟨9395, 9907, 512, 30, 6, 0, false⟩,
   ⟨9907, 10419, 512, 29, 6, 0, false⟩, ⟨10419, 10931, 512, 28, 5, 0, false⟩,
   ⟨10931, 11955, 512, 27, 7, 1, false⟩, ⟨11955, 12979, 512, 25, 6, 0, false⟩,
   ⟨12979, 14003, 512, 23, 6, 0, false⟩, ⟨14003, 15027, 512, 21, 5, 0, false⟩,
   ⟨15027, 16051, 512, 19, 5, 0, false⟩, ⟨16051, 17075, 512, 17, 5, 0, false⟩,
   ⟨17075, 18099, 512, 15, 4, 0, false⟩, ⟨18099, 20147, 512, 13, 7, 0, false⟩,
   ⟨20147, 22195, 512, 9, 6, 0, false⟩, ⟨22195, 24243, 512, 5, 4, 0, false⟩,
   ⟨24243, 24576, 512, 1, 1, 0, false⟩]
theorem pcp055_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 6 48 1 24576 512 3781 512 pcp055_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od6_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od6_s1 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 6
        3781 512 24576 512) :=
  pcp055_oddSeg 6 3781 512 (by decide) 24576 512 (by decide)
    pcp055_od6_s1_boxes rfl pcp055_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
