/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP068Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[2499/2000,1257/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp068_od2_s0_0 :
    pcp068_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_1 :
    pcp068_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_2 :
    pcp068_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_3 :
    pcp068_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_4 :
    pcp068_odBoxOk 2
      ⟨204, 205, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_5 :
    pcp068_odBoxOk 2
      ⟨410, 411, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_6 :
    pcp068_odBoxOk 2
      ⟨822, 823, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_7 :
    pcp068_odBoxOk 2
      ⟨1646, 1647, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s0_8 :
    pcp068_odBoxOk 2
      ⟨3294, 3295, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp068_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 1, true⟩, ⟨204, 205, 64, 45, 14, 1, true⟩,
   ⟨410, 411, 128, 45, 15, 1, true⟩, ⟨822, 823, 256, 51, 14, 4, true⟩,
   ⟨1646, 1647, 512, 51, 15, 4, true⟩, ⟨3294, 3295, 1024, 51, 16, 4, true⟩]
theorem pcp068_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 2 48 1 3295 1024 48 16 pcp068_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od2_s0 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 2
        48 16 3295 1024) :=
  pcp068_oddSeg 2 48 16 (by decide) 3295 1024 (by decide)
    pcp068_od2_s0_boxes rfl pcp068_od2_s0_ok

theorem pcp068_od2_s1_0 :
    pcp068_odBoxOk 2
      ⟨3471, 3473, 1024, 51, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_1 :
    pcp068_odBoxOk 2
      ⟨3473, 3477, 1024, 51, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_2 :
    pcp068_odBoxOk 2
      ⟨3477, 3485, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_3 :
    pcp068_odBoxOk 2
      ⟨3485, 3501, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_4 :
    pcp068_odBoxOk 2
      ⟨3501, 3533, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_5 :
    pcp068_odBoxOk 2
      ⟨3533, 3565, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_6 :
    pcp068_odBoxOk 2
      ⟨3565, 3629, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_7 :
    pcp068_odBoxOk 2
      ⟨3629, 3661, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_8 :
    pcp068_odBoxOk 2
      ⟨3661, 3693, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_9 :
    pcp068_odBoxOk 2
      ⟨3693, 3725, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_10 :
    pcp068_odBoxOk 2
      ⟨3725, 3789, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_11 :
    pcp068_odBoxOk 2
      ⟨3789, 3853, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_12 :
    pcp068_odBoxOk 2
      ⟨3853, 3917, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_13 :
    pcp068_odBoxOk 2
      ⟨3917, 3981, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_14 :
    pcp068_odBoxOk 2
      ⟨3981, 4045, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_15 :
    pcp068_odBoxOk 2
      ⟨4045, 4109, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_16 :
    pcp068_odBoxOk 2
      ⟨4109, 4173, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_17 :
    pcp068_odBoxOk 2
      ⟨4173, 4237, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_18 :
    pcp068_odBoxOk 2
      ⟨4237, 4301, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_19 :
    pcp068_odBoxOk 2
      ⟨4301, 4365, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_20 :
    pcp068_odBoxOk 2
      ⟨4365, 4429, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_21 :
    pcp068_odBoxOk 2
      ⟨4429, 4493, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_22 :
    pcp068_odBoxOk 2
      ⟨4493, 4557, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_23 :
    pcp068_odBoxOk 2
      ⟨4557, 4621, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_24 :
    pcp068_odBoxOk 2
      ⟨4621, 4685, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_25 :
    pcp068_odBoxOk 2
      ⟨4685, 4749, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_26 :
    pcp068_odBoxOk 2
      ⟨4749, 4813, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_27 :
    pcp068_odBoxOk 2
      ⟨4813, 4877, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_28 :
    pcp068_odBoxOk 2
      ⟨4877, 4941, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_29 :
    pcp068_odBoxOk 2
      ⟨4941, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_30 :
    pcp068_odBoxOk 2
      ⟨5005, 5069, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_31 :
    pcp068_odBoxOk 2
      ⟨5069, 5101, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_32 :
    pcp068_odBoxOk 2
      ⟨5101, 5133, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_33 :
    pcp068_odBoxOk 2
      ⟨5133, 5165, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_34 :
    pcp068_odBoxOk 2
      ⟨5165, 5197, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_35 :
    pcp068_odBoxOk 2
      ⟨5197, 5213, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_36 :
    pcp068_odBoxOk 2
      ⟨5213, 5229, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_37 :
    pcp068_odBoxOk 2
      ⟨5229, 5237, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_38 :
    pcp068_odBoxOk 2
      ⟨5237, 5241, 1024, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s1_39 :
    pcp068_odBoxOk 2
      ⟨5241, 5243, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp068_od2_s1_boxes : List OddFastBox :=
  [⟨3471, 3473, 1024, 51, 16, 1, true⟩, ⟨3473, 3477, 1024, 51, 15, 1, true⟩,
   ⟨3477, 3485, 1024, 45, 14, 1, true⟩, ⟨3485, 3501, 1024, 45, 14, 1, true⟩,
   ⟨3501, 3533, 1024, 45, 14, 1, true⟩, ⟨3533, 3565, 1024, 45, 12, 1, true⟩,
   ⟨3565, 3629, 1024, 45, 15, 1, true⟩, ⟨3629, 3661, 1024, 45, 11, 1, false⟩,
   ⟨3661, 3693, 1024, 45, 11, 1, false⟩, ⟨3693, 3725, 1024, 45, 10, 1, false⟩,
   ⟨3725, 3789, 1024, 45, 12, 1, false⟩, ⟨3789, 3853, 1024, 45, 11, 1, false⟩,
   ⟨3853, 3917, 1024, 45, 11, 1, false⟩, ⟨3917, 3981, 1024, 45, 10, 1, false⟩,
   ⟨3981, 4045, 1024, 45, 10, 1, false⟩, ⟨4045, 4109, 1024, 45, 10, 1, false⟩,
   ⟨4109, 4173, 1024, 44, 10, 1, false⟩, ⟨4173, 4237, 1024, 44, 10, 1, false⟩,
   ⟨4237, 4301, 1024, 44, 10, 1, false⟩, ⟨4301, 4365, 1024, 44, 9, 1, false⟩,
   ⟨4365, 4429, 1024, 44, 9, 1, false⟩, ⟨4429, 4493, 1024, 44, 10, 1, false⟩,
   ⟨4493, 4557, 1024, 44, 10, 1, false⟩, ⟨4557, 4621, 1024, 44, 10, 1, false⟩,
   ⟨4621, 4685, 1024, 44, 10, 1, false⟩, ⟨4685, 4749, 1024, 44, 10, 1, false⟩,
   ⟨4749, 4813, 1024, 44, 10, 1, false⟩, ⟨4813, 4877, 1024, 44, 11, 1, false⟩,
   ⟨4877, 4941, 1024, 44, 11, 1, false⟩, ⟨4941, 5005, 1024, 44, 11, 1, false⟩,
   ⟨5005, 5069, 1024, 44, 13, 1, false⟩, ⟨5069, 5101, 1024, 44, 11, 1, false⟩,
   ⟨5101, 5133, 1024, 44, 12, 1, false⟩, ⟨5133, 5165, 1024, 43, 12, 1, false⟩,
   ⟨5165, 5197, 1024, 43, 14, 1, false⟩, ⟨5197, 5213, 1024, 43, 13, 1, false⟩,
   ⟨5213, 5229, 1024, 43, 15, 1, false⟩, ⟨5229, 5237, 1024, 43, 15, 1, false⟩,
   ⟨5237, 5241, 1024, 49, 15, 2, false⟩, ⟨5241, 5243, 1024, 49, 17, 2, false⟩]
theorem pcp068_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 2 48 1 5243 1024 3471 1024 pcp068_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s1_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od2_s1 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 2
        3471 1024 5243 1024) :=
  pcp068_oddSeg 2 3471 1024 (by decide) 5243 1024 (by decide)
    pcp068_od2_s1_boxes rfl pcp068_od2_s1_ok

theorem pcp068_od2_s2_0 :
    pcp068_odBoxOk 2
      ⟨5355, 5359, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_1 :
    pcp068_odBoxOk 2
      ⟨5359, 5367, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_2 :
    pcp068_odBoxOk 2
      ⟨5367, 5383, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_3 :
    pcp068_odBoxOk 2
      ⟨5383, 5399, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_4 :
    pcp068_odBoxOk 2
      ⟨5399, 5431, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_5 :
    pcp068_odBoxOk 2
      ⟨5431, 5463, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_6 :
    pcp068_odBoxOk 2
      ⟨5463, 5495, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_7 :
    pcp068_odBoxOk 2
      ⟨5495, 5527, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_8 :
    pcp068_odBoxOk 2
      ⟨5527, 5591, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_9 :
    pcp068_odBoxOk 2
      ⟨5591, 5655, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_10 :
    pcp068_odBoxOk 2
      ⟨5655, 5719, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_11 :
    pcp068_odBoxOk 2
      ⟨5719, 5783, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_12 :
    pcp068_odBoxOk 2
      ⟨5783, 5847, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_13 :
    pcp068_odBoxOk 2
      ⟨5847, 5975, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_14 :
    pcp068_odBoxOk 2
      ⟨5975, 6103, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_15 :
    pcp068_odBoxOk 2
      ⟨6103, 6231, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_16 :
    pcp068_odBoxOk 2
      ⟨6231, 6359, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_17 :
    pcp068_odBoxOk 2
      ⟨6359, 6487, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_18 :
    pcp068_odBoxOk 2
      ⟨6487, 6615, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_19 :
    pcp068_odBoxOk 2
      ⟨6615, 6743, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_20 :
    pcp068_odBoxOk 2
      ⟨6743, 6871, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_21 :
    pcp068_odBoxOk 2
      ⟨6871, 7127, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_22 :
    pcp068_odBoxOk 2
      ⟨7127, 7383, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_23 :
    pcp068_odBoxOk 2
      ⟨7383, 7639, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_24 :
    pcp068_odBoxOk 2
      ⟨7639, 7895, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_25 :
    pcp068_odBoxOk 2
      ⟨7895, 8151, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_26 :
    pcp068_odBoxOk 2
      ⟨8151, 8407, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_27 :
    pcp068_odBoxOk 2
      ⟨8407, 8663, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_28 :
    pcp068_odBoxOk 2
      ⟨8663, 8919, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_29 :
    pcp068_odBoxOk 2
      ⟨8919, 9175, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_30 :
    pcp068_odBoxOk 2
      ⟨9175, 9431, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_31 :
    pcp068_odBoxOk 2
      ⟨9431, 9687, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_32 :
    pcp068_odBoxOk 2
      ⟨9687, 10199, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_33 :
    pcp068_odBoxOk 2
      ⟨10199, 10711, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_34 :
    pcp068_odBoxOk 2
      ⟨10711, 11223, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_35 :
    pcp068_odBoxOk 2
      ⟨11223, 11735, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_36 :
    pcp068_odBoxOk 2
      ⟨11735, 12247, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_37 :
    pcp068_odBoxOk 2
      ⟨12247, 12759, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_38 :
    pcp068_odBoxOk 2
      ⟨12759, 13271, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_39 :
    pcp068_odBoxOk 2
      ⟨13271, 13783, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_40 :
    pcp068_odBoxOk 2
      ⟨13783, 14295, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_41 :
    pcp068_odBoxOk 2
      ⟨14295, 14807, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_42 :
    pcp068_odBoxOk 2
      ⟨14807, 15319, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_43 :
    pcp068_odBoxOk 2
      ⟨15319, 16343, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_44 :
    pcp068_odBoxOk 2
      ⟨16343, 17367, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_45 :
    pcp068_odBoxOk 2
      ⟨17367, 18391, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_46 :
    pcp068_odBoxOk 2
      ⟨18391, 19415, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_47 :
    pcp068_odBoxOk 2
      ⟨19415, 20439, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_48 :
    pcp068_odBoxOk 2
      ⟨20439, 21463, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_49 :
    pcp068_odBoxOk 2
      ⟨21463, 22487, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_50 :
    pcp068_odBoxOk 2
      ⟨22487, 23511, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_51 :
    pcp068_odBoxOk 2
      ⟨23511, 24535, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_52 :
    pcp068_odBoxOk 2
      ⟨24535, 26583, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_53 :
    pcp068_odBoxOk 2
      ⟨26583, 28631, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_54 :
    pcp068_odBoxOk 2
      ⟨28631, 30679, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_55 :
    pcp068_odBoxOk 2
      ⟨30679, 32727, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_56 :
    pcp068_odBoxOk 2
      ⟨32727, 34775, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_57 :
    pcp068_odBoxOk 2
      ⟨34775, 36823, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_58 :
    pcp068_odBoxOk 2
      ⟨36823, 38871, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_59 :
    pcp068_odBoxOk 2
      ⟨38871, 40919, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_60 :
    pcp068_odBoxOk 2
      ⟨40919, 42967, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_61 :
    pcp068_odBoxOk 2
      ⟨42967, 47063, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od2_s2_62 :
    pcp068_odBoxOk 2
      ⟨47063, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp068_od2_s2_boxes : List OddFastBox :=
  [⟨5355, 5359, 1024, 49, 15, 1, false⟩, ⟨5359, 5367, 1024, 43, 14, 1, false⟩,
   ⟨5367, 5383, 1024, 43, 14, 1, false⟩, ⟨5383, 5399, 1024, 43, 13, 1, false⟩,
   ⟨5399, 5431, 1024, 43, 13, 1, false⟩, ⟨5431, 5463, 1024, 43, 12, 1, false⟩,
   ⟨5463, 5495, 1024, 43, 11, 1, false⟩, ⟨5495, 5527, 1024, 43, 11, 1, false⟩,
   ⟨5527, 5591, 1024, 43, 12, 1, false⟩, ⟨5591, 5655, 1024, 43, 11, 1, false⟩,
   ⟨5655, 5719, 1024, 43, 10, 1, false⟩, ⟨5719, 5783, 1024, 43, 9, 1, false⟩,
   ⟨5783, 5847, 1024, 43, 9, 1, false⟩, ⟨5847, 5975, 1024, 43, 11, 1, false⟩,
   ⟨5975, 6103, 1024, 43, 9, 1, false⟩, ⟨6103, 6231, 1024, 43, 9, 1, false⟩,
   ⟨6231, 6359, 1024, 42, 8, 1, false⟩, ⟨6359, 6487, 1024, 42, 8, 1, false⟩,
   ⟨6487, 6615, 1024, 42, 7, 1, false⟩, ⟨6615, 6743, 1024, 42, 7, 1, false⟩,
   ⟨6743, 6871, 1024, 42, 7, 1, false⟩, ⟨6871, 7127, 1024, 42, 9, 1, false⟩,
   ⟨7127, 7383, 1024, 42, 8, 1, false⟩, ⟨7383, 7639, 1024, 41, 7, 1, false⟩,
   ⟨7639, 7895, 1024, 41, 7, 1, false⟩, ⟨7895, 8151, 1024, 41, 7, 1, false⟩,
   ⟨8151, 8407, 1024, 41, 6, 1, false⟩, ⟨8407, 8663, 1024, 40, 6, 1, false⟩,
   ⟨8663, 8919, 1024, 40, 6, 1, false⟩, ⟨8919, 9175, 1024, 40, 5, 1, false⟩,
   ⟨9175, 9431, 1024, 40, 5, 1, false⟩, ⟨9431, 9687, 1024, 39, 5, 1, false⟩,
   ⟨9687, 10199, 1024, 39, 7, 1, false⟩, ⟨10199, 10711, 1024, 39, 7, 1, false⟩,
   ⟨10711, 11223, 1024, 38, 6, 1, false⟩, ⟨11223, 11735, 1024, 38, 6, 1, false⟩,
   ⟨11735, 12247, 1024, 37, 5, 1, false⟩, ⟨12247, 12759, 1024, 37, 5, 1, false⟩,
   ⟨12759, 13271, 1024, 36, 5, 1, false⟩, ⟨13271, 13783, 1024, 36, 5, 1, false⟩,
   ⟨13783, 14295, 1024, 35, 6, 0, false⟩, ⟨14295, 14807, 1024, 35, 5, 0, false⟩,
   ⟨14807, 15319, 1024, 34, 5, 0, false⟩, ⟨15319, 16343, 1024, 34, 7, 1, false⟩,
   ⟨16343, 17367, 1024, 33, 6, 1, false⟩, ⟨17367, 18391, 1024, 32, 6, 0, false⟩,
   ⟨18391, 19415, 1024, 31, 5, 0, false⟩, ⟨19415, 20439, 1024, 30, 5, 0, false⟩,
   ⟨20439, 21463, 1024, 29, 5, 0, false⟩, ⟨21463, 22487, 1024, 28, 4, 0, false⟩,
   ⟨22487, 23511, 1024, 27, 4, 0, false⟩, ⟨23511, 24535, 1024, 26, 4, 0, false⟩,
   ⟨24535, 26583, 1024, 25, 7, 1, false⟩, ⟨26583, 28631, 1024, 23, 6, 0, false⟩,
   ⟨28631, 30679, 1024, 21, 5, 0, false⟩, ⟨30679, 32727, 1024, 19, 5, 0, false⟩,
   ⟨32727, 34775, 1024, 17, 4, 0, false⟩, ⟨34775, 36823, 1024, 15, 4, 0, false⟩,
   ⟨36823, 38871, 1024, 13, 4, 0, false⟩, ⟨38871, 40919, 1024, 11, 4, 0, false⟩,
   ⟨40919, 42967, 1024, 9, 4, 0, false⟩, ⟨42967, 47063, 1024, 7, 6, 0, false⟩,
   ⟨47063, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp068_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 2 48 1 49152 1024 5355 1024 pcp068_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od2_s2_62 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od2_s2 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 2
        5355 1024 49152 1024) :=
  pcp068_oddSeg 2 5355 1024 (by decide) 49152 1024 (by decide)
    pcp068_od2_s2_boxes rfl pcp068_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
