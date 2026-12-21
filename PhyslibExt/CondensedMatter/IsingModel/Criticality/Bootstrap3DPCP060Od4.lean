/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP060Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[137/100,2199/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp060_od4_s0_0 :
    pcp060_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_1 :
    pcp060_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_2 :
    pcp060_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_3 :
    pcp060_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_4 :
    pcp060_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_5 :
    pcp060_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_6 :
    pcp060_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_7 :
    pcp060_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_8 :
    pcp060_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_9 :
    pcp060_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_10 :
    pcp060_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_11 :
    pcp060_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_12 :
    pcp060_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_13 :
    pcp060_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_14 :
    pcp060_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_15 :
    pcp060_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_16 :
    pcp060_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_17 :
    pcp060_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_18 :
    pcp060_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_19 :
    pcp060_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_20 :
    pcp060_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_21 :
    pcp060_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_22 :
    pcp060_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_23 :
    pcp060_odBoxOk 4
      ⟨772, 773, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_24 :
    pcp060_odBoxOk 4
      ⟨1546, 1547, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s0_25 :
    pcp060_odBoxOk 4
      ⟨3094, 3095, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp060_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 12, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 11, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 13, 1, false⟩, ⟨772, 773, 128, 42, 13, 1, false⟩,
   ⟨1546, 1547, 256, 48, 14, 1, false⟩, ⟨3094, 3095, 512, 48, 15, 1, false⟩]
theorem pcp060_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 3095 512 80 16 pcp060_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp060_od4_s0 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 4
        80 16 3095 512) :=
  pcp060_oddSeg 4 80 16 (by decide) 3095 512 (by decide)
    pcp060_od4_s0_boxes rfl pcp060_od4_s0_ok

theorem pcp060_od4_s1_0 :
    pcp060_odBoxOk 4
      ⟨3207, 3209, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_1 :
    pcp060_odBoxOk 4
      ⟨3209, 3213, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_2 :
    pcp060_odBoxOk 4
      ⟨3213, 3221, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_3 :
    pcp060_odBoxOk 4
      ⟨3221, 3229, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_4 :
    pcp060_odBoxOk 4
      ⟨3229, 3237, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_5 :
    pcp060_odBoxOk 4
      ⟨3237, 3253, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_6 :
    pcp060_odBoxOk 4
      ⟨3253, 3269, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_7 :
    pcp060_odBoxOk 4
      ⟨3269, 3285, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_8 :
    pcp060_odBoxOk 4
      ⟨3285, 3301, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_9 :
    pcp060_odBoxOk 4
      ⟨3301, 3317, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_10 :
    pcp060_odBoxOk 4
      ⟨3317, 3333, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_11 :
    pcp060_odBoxOk 4
      ⟨3333, 3349, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_12 :
    pcp060_odBoxOk 4
      ⟨3349, 3365, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_13 :
    pcp060_odBoxOk 4
      ⟨3365, 3397, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_14 :
    pcp060_odBoxOk 4
      ⟨3397, 3429, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_15 :
    pcp060_odBoxOk 4
      ⟨3429, 3461, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_16 :
    pcp060_odBoxOk 4
      ⟨3461, 3493, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_17 :
    pcp060_odBoxOk 4
      ⟨3493, 3525, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_18 :
    pcp060_odBoxOk 4
      ⟨3525, 3557, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_19 :
    pcp060_odBoxOk 4
      ⟨3557, 3589, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_20 :
    pcp060_odBoxOk 4
      ⟨3589, 3621, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_21 :
    pcp060_odBoxOk 4
      ⟨3621, 3653, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_22 :
    pcp060_odBoxOk 4
      ⟨3653, 3685, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_23 :
    pcp060_odBoxOk 4
      ⟨3685, 3717, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_24 :
    pcp060_odBoxOk 4
      ⟨3717, 3749, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_25 :
    pcp060_odBoxOk 4
      ⟨3749, 3781, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_26 :
    pcp060_odBoxOk 4
      ⟨3781, 3813, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_27 :
    pcp060_odBoxOk 4
      ⟨3813, 3845, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_28 :
    pcp060_odBoxOk 4
      ⟨3845, 3877, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_29 :
    pcp060_odBoxOk 4
      ⟨3877, 3909, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_30 :
    pcp060_odBoxOk 4
      ⟨3909, 3941, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_31 :
    pcp060_odBoxOk 4
      ⟨3941, 4005, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_32 :
    pcp060_odBoxOk 4
      ⟨4005, 4069, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_33 :
    pcp060_odBoxOk 4
      ⟨4069, 4133, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_34 :
    pcp060_odBoxOk 4
      ⟨4133, 4197, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_35 :
    pcp060_odBoxOk 4
      ⟨4197, 4261, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_36 :
    pcp060_odBoxOk 4
      ⟨4261, 4325, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_37 :
    pcp060_odBoxOk 4
      ⟨4325, 4389, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_38 :
    pcp060_odBoxOk 4
      ⟨4389, 4453, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_39 :
    pcp060_odBoxOk 4
      ⟨4453, 4517, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_40 :
    pcp060_odBoxOk 4
      ⟨4517, 4581, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_41 :
    pcp060_odBoxOk 4
      ⟨4581, 4645, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_42 :
    pcp060_odBoxOk 4
      ⟨4645, 4709, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_43 :
    pcp060_odBoxOk 4
      ⟨4709, 4773, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_44 :
    pcp060_odBoxOk 4
      ⟨4773, 4837, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_45 :
    pcp060_odBoxOk 4
      ⟨4837, 4901, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_46 :
    pcp060_odBoxOk 4
      ⟨4901, 4965, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_47 :
    pcp060_odBoxOk 4
      ⟨4965, 5029, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_48 :
    pcp060_odBoxOk 4
      ⟨5029, 5093, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_49 :
    pcp060_odBoxOk 4
      ⟨5093, 5157, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_50 :
    pcp060_odBoxOk 4
      ⟨5157, 5221, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_51 :
    pcp060_odBoxOk 4
      ⟨5221, 5285, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_52 :
    pcp060_odBoxOk 4
      ⟨5285, 5349, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_53 :
    pcp060_odBoxOk 4
      ⟨5349, 5413, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_54 :
    pcp060_odBoxOk 4
      ⟨5413, 5477, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_55 :
    pcp060_odBoxOk 4
      ⟨5477, 5541, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_56 :
    pcp060_odBoxOk 4
      ⟨5541, 5605, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_57 :
    pcp060_odBoxOk 4
      ⟨5605, 5669, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_58 :
    pcp060_odBoxOk 4
      ⟨5669, 5733, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_59 :
    pcp060_odBoxOk 4
      ⟨5733, 5797, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_60 :
    pcp060_odBoxOk 4
      ⟨5797, 5861, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_61 :
    pcp060_odBoxOk 4
      ⟨5861, 5925, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_62 :
    pcp060_odBoxOk 4
      ⟨5925, 5989, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_63 :
    pcp060_odBoxOk 4
      ⟨5989, 6053, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_64 :
    pcp060_odBoxOk 4
      ⟨6053, 6117, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_65 :
    pcp060_odBoxOk 4
      ⟨6117, 6181, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_66 :
    pcp060_odBoxOk 4
      ⟨6181, 6245, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_67 :
    pcp060_odBoxOk 4
      ⟨6245, 6309, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_68 :
    pcp060_odBoxOk 4
      ⟨6309, 6373, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_69 :
    pcp060_odBoxOk 4
      ⟨6373, 6437, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_70 :
    pcp060_odBoxOk 4
      ⟨6437, 6565, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_71 :
    pcp060_odBoxOk 4
      ⟨6565, 6693, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_72 :
    pcp060_odBoxOk 4
      ⟨6693, 6821, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_73 :
    pcp060_odBoxOk 4
      ⟨6821, 6949, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_74 :
    pcp060_odBoxOk 4
      ⟨6949, 7077, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_75 :
    pcp060_odBoxOk 4
      ⟨7077, 7205, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_76 :
    pcp060_odBoxOk 4
      ⟨7205, 7333, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_77 :
    pcp060_odBoxOk 4
      ⟨7333, 7461, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_78 :
    pcp060_odBoxOk 4
      ⟨7461, 7589, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_79 :
    pcp060_odBoxOk 4
      ⟨7589, 7717, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_80 :
    pcp060_odBoxOk 4
      ⟨7717, 7845, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_81 :
    pcp060_odBoxOk 4
      ⟨7845, 7973, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_82 :
    pcp060_odBoxOk 4
      ⟨7973, 8101, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_83 :
    pcp060_odBoxOk 4
      ⟨8101, 8229, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_84 :
    pcp060_odBoxOk 4
      ⟨8229, 8357, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_85 :
    pcp060_odBoxOk 4
      ⟨8357, 8485, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_86 :
    pcp060_odBoxOk 4
      ⟨8485, 8613, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_87 :
    pcp060_odBoxOk 4
      ⟨8613, 8869, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_88 :
    pcp060_odBoxOk 4
      ⟨8869, 9125, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_89 :
    pcp060_odBoxOk 4
      ⟨9125, 9381, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_90 :
    pcp060_odBoxOk 4
      ⟨9381, 9637, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_91 :
    pcp060_odBoxOk 4
      ⟨9637, 9893, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_92 :
    pcp060_odBoxOk 4
      ⟨9893, 10149, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_93 :
    pcp060_odBoxOk 4
      ⟨10149, 10405, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_94 :
    pcp060_odBoxOk 4
      ⟨10405, 10661, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_95 :
    pcp060_odBoxOk 4
      ⟨10661, 10917, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_96 :
    pcp060_odBoxOk 4
      ⟨10917, 11173, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_97 :
    pcp060_odBoxOk 4
      ⟨11173, 11429, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_98 :
    pcp060_odBoxOk 4
      ⟨11429, 11685, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_99 :
    pcp060_odBoxOk 4
      ⟨11685, 11941, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_100 :
    pcp060_odBoxOk 4
      ⟨11941, 12197, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_101 :
    pcp060_odBoxOk 4
      ⟨12197, 12453, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_102 :
    pcp060_odBoxOk 4
      ⟨12453, 12965, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_103 :
    pcp060_odBoxOk 4
      ⟨12965, 13477, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_104 :
    pcp060_odBoxOk 4
      ⟨13477, 13989, 512, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_105 :
    pcp060_odBoxOk 4
      ⟨13989, 14501, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_106 :
    pcp060_odBoxOk 4
      ⟨14501, 15013, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_107 :
    pcp060_odBoxOk 4
      ⟨15013, 15525, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_108 :
    pcp060_odBoxOk 4
      ⟨15525, 16037, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_109 :
    pcp060_odBoxOk 4
      ⟨16037, 16549, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_110 :
    pcp060_odBoxOk 4
      ⟨16549, 17061, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_111 :
    pcp060_odBoxOk 4
      ⟨17061, 17573, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_112 :
    pcp060_odBoxOk 4
      ⟨17573, 18085, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_113 :
    pcp060_odBoxOk 4
      ⟨18085, 18597, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_114 :
    pcp060_odBoxOk 4
      ⟨18597, 19109, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_115 :
    pcp060_odBoxOk 4
      ⟨19109, 19621, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_116 :
    pcp060_odBoxOk 4
      ⟨19621, 20645, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_117 :
    pcp060_odBoxOk 4
      ⟨20645, 21669, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_118 :
    pcp060_odBoxOk 4
      ⟨21669, 22693, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_119 :
    pcp060_odBoxOk 4
      ⟨45386, 47269, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od4_s1_120 :
    pcp060_odBoxOk 4
      ⟨47269, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp060_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3207, 3209, 512, 48, 12, 1, false⟩, ⟨3209, 3213, 512, 42, 12, 1, false⟩,
   ⟨3213, 3221, 512, 42, 12, 1, false⟩, ⟨3221, 3229, 512, 42, 11, 1, false⟩,
   ⟨3229, 3237, 512, 42, 11, 1, false⟩, ⟨3237, 3253, 512, 42, 13, 1, false⟩,
   ⟨3253, 3269, 512, 42, 11, 1, false⟩, ⟨3269, 3285, 512, 42, 11, 1, false⟩,
   ⟨3285, 3301, 512, 42, 10, 1, false⟩, ⟨3301, 3317, 512, 42, 10, 1, false⟩,
   ⟨3317, 3333, 512, 42, 9, 1, false⟩, ⟨3333, 3349, 512, 42, 9, 1, false⟩,
   ⟨3349, 3365, 512, 42, 9, 1, false⟩, ⟨3365, 3397, 512, 42, 12, 1, false⟩,
   ⟨3397, 3429, 512, 42, 10, 1, false⟩, ⟨3429, 3461, 512, 42, 9, 1, false⟩,
   ⟨3461, 3493, 512, 42, 9, 1, false⟩, ⟨3493, 3525, 512, 42, 9, 1, false⟩,
   ⟨3525, 3557, 512, 42, 9, 1, false⟩, ⟨3557, 3589, 512, 42, 9, 1, false⟩,
   ⟨3589, 3621, 512, 41, 8, 1, false⟩, ⟨3621, 3653, 512, 41, 8, 1, false⟩,
   ⟨3653, 3685, 512, 41, 8, 1, false⟩, ⟨3685, 3717, 512, 41, 7, 1, false⟩,
   ⟨3717, 3749, 512, 41, 7, 1, false⟩, ⟨3749, 3781, 512, 41, 7, 1, false⟩,
   ⟨3781, 3813, 512, 41, 7, 1, false⟩, ⟨3813, 3845, 512, 41, 7, 1, false⟩,
   ⟨3845, 3877, 512, 41, 7, 1, false⟩, ⟨3877, 3909, 512, 41, 7, 1, false⟩,
   ⟨3909, 3941, 512, 41, 7, 1, false⟩, ⟨3941, 4005, 512, 41, 12, 1, false⟩,
   ⟨4005, 4069, 512, 41, 9, 1, false⟩, ⟨4069, 4133, 512, 41, 9, 1, false⟩,
   ⟨4133, 4197, 512, 40, 9, 1, false⟩, ⟨4197, 4261, 512, 40, 9, 1, false⟩,
   ⟨4261, 4325, 512, 40, 8, 1, false⟩, ⟨4325, 4389, 512, 40, 8, 1, false⟩,
   ⟨4389, 4453, 512, 40, 7, 1, false⟩, ⟨4453, 4517, 512, 40, 7, 1, false⟩,
   ⟨4517, 4581, 512, 40, 7, 1, false⟩, ⟨4581, 4645, 512, 40, 7, 1, false⟩,
   ⟨4645, 4709, 512, 39, 7, 1, false⟩, ⟨4709, 4773, 512, 39, 7, 1, false⟩,
   ⟨4773, 4837, 512, 39, 7, 1, false⟩, ⟨4837, 4901, 512, 39, 7, 1, false⟩,
   ⟨4901, 4965, 512, 39, 7, 1, false⟩, ⟨4965, 5029, 512, 39, 7, 1, false⟩,
   ⟨5029, 5093, 512, 39, 7, 1, false⟩, ⟨5093, 5157, 512, 39, 7, 1, false⟩,
   ⟨5157, 5221, 512, 38, 7, 1, false⟩, ⟨5221, 5285, 512, 38, 7, 1, false⟩,
   ⟨5285, 5349, 512, 38, 7, 1, false⟩, ⟨5349, 5413, 512, 38, 7, 1, false⟩,
   ⟨5413, 5477, 512, 38, 7, 1, false⟩, ⟨5477, 5541, 512, 38, 7, 1, false⟩,
   ⟨5541, 5605, 512, 38, 7, 1, false⟩, ⟨5605, 5669, 512, 38, 7, 1, false⟩,
   ⟨5669, 5733, 512, 37, 7, 1, false⟩, ⟨5733, 5797, 512, 37, 6, 1, false⟩]
def pcp060_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨5797, 5861, 512, 37, 6, 1, false⟩, ⟨5861, 5925, 512, 37, 6, 1, false⟩,
   ⟨5925, 5989, 512, 37, 6, 1, false⟩, ⟨5989, 6053, 512, 37, 5, 1, false⟩,
   ⟨6053, 6117, 512, 37, 5, 1, false⟩, ⟨6117, 6181, 512, 37, 5, 1, false⟩,
   ⟨6181, 6245, 512, 36, 5, 1, false⟩, ⟨6245, 6309, 512, 36, 5, 1, false⟩,
   ⟨6309, 6373, 512, 36, 5, 1, false⟩, ⟨6373, 6437, 512, 36, 5, 1, false⟩,
   ⟨6437, 6565, 512, 36, 9, 1, false⟩, ⟨6565, 6693, 512, 36, 7, 1, false⟩,
   ⟨6693, 6821, 512, 35, 7, 1, false⟩, ⟨6821, 6949, 512, 35, 7, 1, false⟩,
   ⟨6949, 7077, 512, 35, 6, 1, false⟩, ⟨7077, 7205, 512, 35, 5, 1, false⟩,
   ⟨7205, 7333, 512, 34, 5, 1, false⟩, ⟨7333, 7461, 512, 34, 5, 1, false⟩,
   ⟨7461, 7589, 512, 34, 5, 1, false⟩, ⟨7589, 7717, 512, 34, 5, 1, false⟩,
   ⟨7717, 7845, 512, 33, 5, 1, false⟩, ⟨7845, 7973, 512, 33, 5, 1, false⟩,
   ⟨7973, 8101, 512, 33, 5, 1, false⟩, ⟨8101, 8229, 512, 33, 5, 1, false⟩,
   ⟨8229, 8357, 512, 32, 5, 1, false⟩, ⟨8357, 8485, 512, 32, 5, 1, false⟩,
   ⟨8485, 8613, 512, 32, 5, 1, false⟩, ⟨8613, 8869, 512, 32, 7, 1, false⟩,
   ⟨8869, 9125, 512, 31, 6, 1, false⟩, ⟨9125, 9381, 512, 31, 5, 1, false⟩,
   ⟨9381, 9637, 512, 30, 5, 1, false⟩, ⟨9637, 9893, 512, 30, 5, 1, false⟩,
   ⟨9893, 10149, 512, 29, 5, 1, false⟩, ⟨10149, 10405, 512, 29, 5, 1, false⟩,
   ⟨10405, 10661, 512, 28, 5, 1, false⟩, ⟨10661, 10917, 512, 28, 6, 0, false⟩,
   ⟨10917, 11173, 512, 27, 5, 0, false⟩, ⟨11173, 11429, 512, 27, 5, 0, false⟩,
   ⟨11429, 11685, 512, 26, 5, 0, false⟩, ⟨11685, 11941, 512, 26, 5, 0, false⟩,
   ⟨11941, 12197, 512, 25, 5, 0, false⟩, ⟨12197, 12453, 512, 25, 5, 0, false⟩,
   ⟨12453, 12965, 512, 24, 7, 1, false⟩, ⟨12965, 13477, 512, 23, 5, 1, false⟩,
   ⟨13477, 13989, 512, 22, 6, 0, false⟩, ⟨13989, 14501, 512, 21, 5, 0, false⟩,
   ⟨14501, 15013, 512, 20, 5, 0, false⟩, ⟨15013, 15525, 512, 19, 5, 0, false⟩,
   ⟨15525, 16037, 512, 18, 5, 0, false⟩, ⟨16037, 16549, 512, 17, 5, 0, false⟩,
   ⟨16549, 17061, 512, 16, 4, 0, false⟩, ⟨17061, 17573, 512, 15, 4, 0, false⟩,
   ⟨17573, 18085, 512, 14, 4, 0, false⟩, ⟨18085, 18597, 512, 13, 4, 0, false⟩,
   ⟨18597, 19109, 512, 12, 4, 0, false⟩, ⟨19109, 19621, 512, 11, 4, 0, false⟩,
   ⟨19621, 20645, 512, 10, 7, 1, false⟩, ⟨20645, 21669, 512, 8, 5, 0, false⟩,
   ⟨21669, 22693, 512, 6, 5, 0, false⟩, ⟨45386, 47269, 1024, 4, 3, 0, false⟩]
def pcp060_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨47269, 49152, 1024, 2, 2, 0, false⟩]
def pcp060_od4_s1_boxes : List OddFastBox :=
  pcp060_od4_s1_boxes_c0 ++ pcp060_od4_s1_boxes_c1 ++ pcp060_od4_s1_boxes_c2
private theorem pcp060_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      5797 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      3207 512 (pcp060_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_59 <|
  hr
private theorem pcp060_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      47269 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      5797 512 (pcp060_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_119 <|
  hr
private theorem pcp060_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      47269 1024 pcp060_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od4_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp060_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 4 48 1 49152 1024
      3207 512 pcp060_od4_s1_boxes = true :=
  pcp060_od4_s1_ok_s0 <|
  pcp060_od4_s1_ok_s1 <|
  pcp060_od4_s1_ok_last

theorem pcp060_od4_s1 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 4
        3207 512 49152 1024) :=
  pcp060_oddSeg 4 3207 512 (by decide) 49152 1024 (by decide)
    pcp060_od4_s1_boxes rfl pcp060_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
