/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_ev4_s0_0 :
    pcp028_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_1 :
    pcp028_evBoxOk 4
      ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_2 :
    pcp028_evBoxOk 4
      ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_3 :
    pcp028_evBoxOk 4
      ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_4 :
    pcp028_evBoxOk 4
      ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_5 :
    pcp028_evBoxOk 4
      ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_6 :
    pcp028_evBoxOk 4
      ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_7 :
    pcp028_evBoxOk 4
      ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_8 :
    pcp028_evBoxOk 4
      ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_9 :
    pcp028_evBoxOk 4
      ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_10 :
    pcp028_evBoxOk 4
      ⟨659, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_11 :
    pcp028_evBoxOk 4
      ⟨661, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_12 :
    pcp028_evBoxOk 4
      ⟨663, 665, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_13 :
    pcp028_evBoxOk 4
      ⟨665, 666, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_14 :
    pcp028_evBoxOk 4
      ⟨666, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_15 :
    pcp028_evBoxOk 4
      ⟨667, 668, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_16 :
    pcp028_evBoxOk 4
      ⟨668, 669, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_17 :
    pcp028_evBoxOk 4
      ⟨1338, 1339, 256, 26, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_18 :
    pcp028_evBoxOk 4
      ⟨1339, 1340, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_19 :
    pcp028_evBoxOk 4
      ⟨1340, 1341, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s0_20 :
    pcp028_evBoxOk 4
      ⟨2682, 2683, 512, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp028_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 643, 128, 22, 6, 1⟩, ⟨643, 645, 128, 22, 6, 1⟩,
   ⟨645, 647, 128, 22, 6, 1⟩, ⟨647, 649, 128, 22, 6, 1⟩, ⟨649, 651, 128, 22, 6, 1⟩,
   ⟨651, 653, 128, 22, 6, 1⟩, ⟨653, 655, 128, 22, 6, 1⟩, ⟨655, 657, 128, 22, 6, 1⟩,
   ⟨657, 659, 128, 22, 6, 1⟩, ⟨659, 661, 128, 22, 7, 1⟩, ⟨661, 663, 128, 22, 7, 1⟩,
   ⟨663, 665, 128, 22, 8, 2⟩, ⟨665, 666, 128, 22, 7, 1⟩, ⟨666, 667, 128, 22, 7, 1⟩,
   ⟨667, 668, 128, 22, 7, 1⟩, ⟨668, 669, 128, 22, 7, 2⟩, ⟨1338, 1339, 256, 26, 7, 1⟩,
   ⟨1339, 1340, 256, 26, 7, 2⟩, ⟨1340, 1341, 256, 26, 8, 2⟩, ⟨2682, 2683, 512, 26, 8, 2⟩]
theorem pcp028_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 2683 512 640 128 pcp028_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp028_ev4_s0 :
    OnRect 1030 1034 2705 2720 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 4
        640 128 2683 512) :=
  pcp028_evenSeg 4 640 128 (by decide) 2683 512 (by decide)
    pcp028_ev4_s0_boxes rfl pcp028_ev4_s0_ok

theorem pcp028_ev4_s1_0 :
    pcp028_evBoxOk 4
      ⟨2723, 2725, 512, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_1 :
    pcp028_evBoxOk 4
      ⟨2725, 2729, 512, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_2 :
    pcp028_evBoxOk 4
      ⟨2729, 2733, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_3 :
    pcp028_evBoxOk 4
      ⟨2733, 2737, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_4 :
    pcp028_evBoxOk 4
      ⟨2737, 2741, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_5 :
    pcp028_evBoxOk 4
      ⟨2741, 2745, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_6 :
    pcp028_evBoxOk 4
      ⟨2745, 2753, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_7 :
    pcp028_evBoxOk 4
      ⟨2753, 2761, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_8 :
    pcp028_evBoxOk 4
      ⟨2761, 2769, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_9 :
    pcp028_evBoxOk 4
      ⟨2769, 2777, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_10 :
    pcp028_evBoxOk 4
      ⟨2777, 2785, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_11 :
    pcp028_evBoxOk 4
      ⟨2785, 2793, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_12 :
    pcp028_evBoxOk 4
      ⟨2793, 2801, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_13 :
    pcp028_evBoxOk 4
      ⟨2801, 2809, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_14 :
    pcp028_evBoxOk 4
      ⟨2809, 2817, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_15 :
    pcp028_evBoxOk 4
      ⟨2817, 2825, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_16 :
    pcp028_evBoxOk 4
      ⟨2825, 2833, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_17 :
    pcp028_evBoxOk 4
      ⟨2833, 2849, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_18 :
    pcp028_evBoxOk 4
      ⟨2849, 2865, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_19 :
    pcp028_evBoxOk 4
      ⟨2865, 2881, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_20 :
    pcp028_evBoxOk 4
      ⟨2881, 2897, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_21 :
    pcp028_evBoxOk 4
      ⟨2897, 2913, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_22 :
    pcp028_evBoxOk 4
      ⟨2913, 2929, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_23 :
    pcp028_evBoxOk 4
      ⟨2929, 2945, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_24 :
    pcp028_evBoxOk 4
      ⟨2945, 2961, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_25 :
    pcp028_evBoxOk 4
      ⟨2961, 2977, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_26 :
    pcp028_evBoxOk 4
      ⟨2977, 2993, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_27 :
    pcp028_evBoxOk 4
      ⟨2993, 3009, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_28 :
    pcp028_evBoxOk 4
      ⟨3009, 3025, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_29 :
    pcp028_evBoxOk 4
      ⟨3025, 3041, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_30 :
    pcp028_evBoxOk 4
      ⟨3041, 3057, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_31 :
    pcp028_evBoxOk 4
      ⟨3057, 3073, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_32 :
    pcp028_evBoxOk 4
      ⟨3073, 3081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_33 :
    pcp028_evBoxOk 4
      ⟨3081, 3089, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_34 :
    pcp028_evBoxOk 4
      ⟨3089, 3097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_35 :
    pcp028_evBoxOk 4
      ⟨3097, 3105, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_36 :
    pcp028_evBoxOk 4
      ⟨3105, 3113, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_37 :
    pcp028_evBoxOk 4
      ⟨3113, 3121, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_38 :
    pcp028_evBoxOk 4
      ⟨3121, 3129, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_39 :
    pcp028_evBoxOk 4
      ⟨3129, 3137, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_40 :
    pcp028_evBoxOk 4
      ⟨3137, 3145, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_41 :
    pcp028_evBoxOk 4
      ⟨3145, 3153, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_42 :
    pcp028_evBoxOk 4
      ⟨3153, 3161, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_43 :
    pcp028_evBoxOk 4
      ⟨3161, 3169, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_44 :
    pcp028_evBoxOk 4
      ⟨3169, 3177, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_45 :
    pcp028_evBoxOk 4
      ⟨3177, 3185, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_46 :
    pcp028_evBoxOk 4
      ⟨3185, 3193, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_47 :
    pcp028_evBoxOk 4
      ⟨3193, 3201, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_48 :
    pcp028_evBoxOk 4
      ⟨3201, 3209, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_49 :
    pcp028_evBoxOk 4
      ⟨3209, 3217, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_50 :
    pcp028_evBoxOk 4
      ⟨3217, 3225, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_51 :
    pcp028_evBoxOk 4
      ⟨3225, 3233, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_52 :
    pcp028_evBoxOk 4
      ⟨3233, 3241, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_53 :
    pcp028_evBoxOk 4
      ⟨3241, 3249, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_54 :
    pcp028_evBoxOk 4
      ⟨3249, 3257, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_55 :
    pcp028_evBoxOk 4
      ⟨3257, 3265, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_56 :
    pcp028_evBoxOk 4
      ⟨3265, 3273, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_57 :
    pcp028_evBoxOk 4
      ⟨3273, 3277, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_58 :
    pcp028_evBoxOk 4
      ⟨3277, 3281, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_59 :
    pcp028_evBoxOk 4
      ⟨3281, 3285, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_60 :
    pcp028_evBoxOk 4
      ⟨3285, 3289, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_61 :
    pcp028_evBoxOk 4
      ⟨3289, 3293, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_62 :
    pcp028_evBoxOk 4
      ⟨3293, 3297, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_63 :
    pcp028_evBoxOk 4
      ⟨3297, 3301, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_64 :
    pcp028_evBoxOk 4
      ⟨3301, 3305, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_65 :
    pcp028_evBoxOk 4
      ⟨3305, 3309, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_66 :
    pcp028_evBoxOk 4
      ⟨3309, 3313, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_67 :
    pcp028_evBoxOk 4
      ⟨3313, 3317, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_68 :
    pcp028_evBoxOk 4
      ⟨3317, 3321, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_69 :
    pcp028_evBoxOk 4
      ⟨3321, 3325, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_70 :
    pcp028_evBoxOk 4
      ⟨3325, 3329, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_71 :
    pcp028_evBoxOk 4
      ⟨3329, 3333, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_72 :
    pcp028_evBoxOk 4
      ⟨3333, 3337, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_73 :
    pcp028_evBoxOk 4
      ⟨3337, 3341, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_74 :
    pcp028_evBoxOk 4
      ⟨3341, 3345, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_75 :
    pcp028_evBoxOk 4
      ⟨3345, 3349, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_76 :
    pcp028_evBoxOk 4
      ⟨3349, 3351, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_77 :
    pcp028_evBoxOk 4
      ⟨3351, 3353, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_78 :
    pcp028_evBoxOk 4
      ⟨3353, 3355, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_79 :
    pcp028_evBoxOk 4
      ⟨3355, 3357, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_80 :
    pcp028_evBoxOk 4
      ⟨3357, 3359, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_81 :
    pcp028_evBoxOk 4
      ⟨3359, 3361, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_82 :
    pcp028_evBoxOk 4
      ⟨3361, 3363, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_83 :
    pcp028_evBoxOk 4
      ⟨3363, 3365, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_84 :
    pcp028_evBoxOk 4
      ⟨3365, 3367, 512, 25, 9, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_85 :
    pcp028_evBoxOk 4
      ⟨3367, 3368, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_86 :
    pcp028_evBoxOk 4
      ⟨3368, 3369, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s1_87 :
    pcp028_evBoxOk 4
      ⟨3369, 3370, 512, 25, 9, 2⟩ = true := by
  decide +kernel
def pcp028_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨2723, 2725, 512, 26, 7, 2⟩, ⟨2725, 2729, 512, 22, 8, 2⟩, ⟨2729, 2733, 512, 22, 7, 2⟩,
   ⟨2733, 2737, 512, 22, 7, 1⟩, ⟨2737, 2741, 512, 22, 7, 1⟩, ⟨2741, 2745, 512, 22, 7, 1⟩,
   ⟨2745, 2753, 512, 22, 7, 2⟩, ⟨2753, 2761, 512, 22, 7, 1⟩, ⟨2761, 2769, 512, 22, 7, 1⟩,
   ⟨2769, 2777, 512, 22, 6, 1⟩, ⟨2777, 2785, 512, 22, 6, 1⟩, ⟨2785, 2793, 512, 22, 6, 1⟩,
   ⟨2793, 2801, 512, 22, 6, 1⟩, ⟨2801, 2809, 512, 22, 6, 1⟩, ⟨2809, 2817, 512, 22, 6, 1⟩,
   ⟨2817, 2825, 512, 22, 6, 1⟩, ⟨2825, 2833, 512, 22, 6, 1⟩, ⟨2833, 2849, 512, 22, 7, 2⟩,
   ⟨2849, 2865, 512, 22, 7, 1⟩, ⟨2865, 2881, 512, 22, 6, 1⟩, ⟨2881, 2897, 512, 22, 6, 1⟩,
   ⟨2897, 2913, 512, 22, 6, 1⟩, ⟨2913, 2929, 512, 22, 6, 1⟩, ⟨2929, 2945, 512, 22, 6, 1⟩,
   ⟨2945, 2961, 512, 22, 6, 1⟩, ⟨2961, 2977, 512, 22, 6, 1⟩, ⟨2977, 2993, 512, 22, 6, 1⟩,
   ⟨2993, 3009, 512, 22, 6, 1⟩, ⟨3009, 3025, 512, 22, 6, 1⟩, ⟨3025, 3041, 512, 22, 7, 1⟩,
   ⟨3041, 3057, 512, 22, 7, 2⟩, ⟨3057, 3073, 512, 22, 7, 2⟩, ⟨3073, 3081, 512, 21, 6, 1⟩,
   ⟨3081, 3089, 512, 21, 6, 1⟩, ⟨3089, 3097, 512, 21, 6, 1⟩, ⟨3097, 3105, 512, 21, 6, 1⟩,
   ⟨3105, 3113, 512, 21, 6, 1⟩, ⟨3113, 3121, 512, 21, 6, 1⟩, ⟨3121, 3129, 512, 21, 6, 1⟩,
   ⟨3129, 3137, 512, 21, 6, 1⟩, ⟨3137, 3145, 512, 21, 6, 1⟩, ⟨3145, 3153, 512, 21, 6, 1⟩,
   ⟨3153, 3161, 512, 21, 6, 1⟩, ⟨3161, 3169, 512, 21, 6, 1⟩, ⟨3169, 3177, 512, 21, 6, 1⟩,
   ⟨3177, 3185, 512, 21, 6, 1⟩, ⟨3185, 3193, 512, 21, 6, 1⟩, ⟨3193, 3201, 512, 21, 6, 1⟩,
   ⟨3201, 3209, 512, 21, 6, 1⟩, ⟨3209, 3217, 512, 21, 7, 1⟩, ⟨3217, 3225, 512, 21, 7, 1⟩,
   ⟨3225, 3233, 512, 21, 7, 1⟩, ⟨3233, 3241, 512, 21, 7, 1⟩, ⟨3241, 3249, 512, 21, 7, 1⟩,
   ⟨3249, 3257, 512, 21, 7, 2⟩, ⟨3257, 3265, 512, 21, 7, 2⟩, ⟨3265, 3273, 512, 21, 8, 2⟩,
   ⟨3273, 3277, 512, 21, 7, 1⟩, ⟨3277, 3281, 512, 21, 7, 1⟩, ⟨3281, 3285, 512, 21, 7, 1⟩]
def pcp028_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨3285, 3289, 512, 21, 7, 1⟩, ⟨3289, 3293, 512, 21, 7, 1⟩, ⟨3293, 3297, 512, 21, 7, 1⟩,
   ⟨3297, 3301, 512, 21, 7, 1⟩, ⟨3301, 3305, 512, 21, 7, 1⟩, ⟨3305, 3309, 512, 21, 7, 1⟩,
   ⟨3309, 3313, 512, 21, 7, 1⟩, ⟨3313, 3317, 512, 21, 7, 1⟩, ⟨3317, 3321, 512, 21, 8, 1⟩,
   ⟨3321, 3325, 512, 21, 7, 2⟩, ⟨3325, 3329, 512, 21, 7, 2⟩, ⟨3329, 3333, 512, 21, 7, 2⟩,
   ⟨3333, 3337, 512, 21, 7, 2⟩, ⟨3337, 3341, 512, 21, 7, 2⟩, ⟨3341, 3345, 512, 21, 8, 2⟩,
   ⟨3345, 3349, 512, 21, 8, 2⟩, ⟨3349, 3351, 512, 25, 7, 2⟩, ⟨3351, 3353, 512, 25, 7, 2⟩,
   ⟨3353, 3355, 512, 25, 7, 2⟩, ⟨3355, 3357, 512, 25, 7, 2⟩, ⟨3357, 3359, 512, 25, 7, 2⟩,
   ⟨3359, 3361, 512, 25, 8, 2⟩, ⟨3361, 3363, 512, 25, 8, 2⟩, ⟨3363, 3365, 512, 25, 8, 2⟩,
   ⟨3365, 3367, 512, 25, 9, 2⟩, ⟨3367, 3368, 512, 25, 8, 2⟩, ⟨3368, 3369, 512, 25, 8, 2⟩,
   ⟨3369, 3370, 512, 25, 9, 2⟩]
def pcp028_ev4_s1_boxes : List EvenFastBox :=
  pcp028_ev4_s1_boxes_c0 ++ pcp028_ev4_s1_boxes_c1
private theorem pcp028_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 3370 512
      3285 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 3370 512
      2723 512 (pcp028_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_59 <|
  hr
private theorem pcp028_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 3370 512
      3285 512 pcp028_ev4_s1_boxes_c1 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s1_87 <|
  checkEvenSegFast_nil (by decide)
theorem pcp028_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 3370 512
      2723 512 pcp028_ev4_s1_boxes = true :=
  pcp028_ev4_s1_ok_s0 <|
  pcp028_ev4_s1_ok_last

theorem pcp028_ev4_s1 :
    OnRect 1030 1034 2705 2720 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 4
        2723 512 3370 512) :=
  pcp028_evenSeg 4 2723 512 (by decide) 3370 512 (by decide)
    pcp028_ev4_s1_boxes rfl pcp028_ev4_s1_ok

theorem pcp028_ev4_s2_0 :
    pcp028_evBoxOk 4
      ⟨3602, 3603, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_1 :
    pcp028_evBoxOk 4
      ⟨3603, 3604, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_2 :
    pcp028_evBoxOk 4
      ⟨3604, 3605, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_3 :
    pcp028_evBoxOk 4
      ⟨3605, 3607, 512, 25, 9, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_4 :
    pcp028_evBoxOk 4
      ⟨3607, 3609, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_5 :
    pcp028_evBoxOk 4
      ⟨3609, 3611, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_6 :
    pcp028_evBoxOk 4
      ⟨3611, 3613, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_7 :
    pcp028_evBoxOk 4
      ⟨3613, 3615, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_8 :
    pcp028_evBoxOk 4
      ⟨3615, 3617, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_9 :
    pcp028_evBoxOk 4
      ⟨3617, 3619, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_10 :
    pcp028_evBoxOk 4
      ⟨3619, 3621, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_11 :
    pcp028_evBoxOk 4
      ⟨3621, 3623, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_12 :
    pcp028_evBoxOk 4
      ⟨3623, 3625, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_13 :
    pcp028_evBoxOk 4
      ⟨3625, 3627, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_14 :
    pcp028_evBoxOk 4
      ⟨3627, 3629, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_15 :
    pcp028_evBoxOk 4
      ⟨3629, 3631, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_16 :
    pcp028_evBoxOk 4
      ⟨3631, 3633, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_17 :
    pcp028_evBoxOk 4
      ⟨3633, 3635, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_18 :
    pcp028_evBoxOk 4
      ⟨3635, 3637, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_19 :
    pcp028_evBoxOk 4
      ⟨3637, 3639, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_20 :
    pcp028_evBoxOk 4
      ⟨3639, 3641, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_21 :
    pcp028_evBoxOk 4
      ⟨3641, 3643, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_22 :
    pcp028_evBoxOk 4
      ⟨3643, 3645, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_23 :
    pcp028_evBoxOk 4
      ⟨3645, 3647, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_24 :
    pcp028_evBoxOk 4
      ⟨3647, 3649, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_25 :
    pcp028_evBoxOk 4
      ⟨3649, 3651, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_26 :
    pcp028_evBoxOk 4
      ⟨3651, 3653, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_27 :
    pcp028_evBoxOk 4
      ⟨3653, 3655, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_28 :
    pcp028_evBoxOk 4
      ⟨3655, 3657, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_29 :
    pcp028_evBoxOk 4
      ⟨3657, 3659, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_30 :
    pcp028_evBoxOk 4
      ⟨3659, 3661, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_31 :
    pcp028_evBoxOk 4
      ⟨3661, 3663, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_32 :
    pcp028_evBoxOk 4
      ⟨3663, 3665, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_33 :
    pcp028_evBoxOk 4
      ⟨3665, 3667, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_34 :
    pcp028_evBoxOk 4
      ⟨3667, 3669, 512, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_35 :
    pcp028_evBoxOk 4
      ⟨3669, 3673, 512, 21, 9, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_36 :
    pcp028_evBoxOk 4
      ⟨3673, 3677, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_37 :
    pcp028_evBoxOk 4
      ⟨3677, 3681, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_38 :
    pcp028_evBoxOk 4
      ⟨3681, 3685, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_39 :
    pcp028_evBoxOk 4
      ⟨3685, 3689, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_40 :
    pcp028_evBoxOk 4
      ⟨3689, 3693, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_41 :
    pcp028_evBoxOk 4
      ⟨3693, 3697, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_42 :
    pcp028_evBoxOk 4
      ⟨3697, 3701, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_43 :
    pcp028_evBoxOk 4
      ⟨3701, 3705, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_44 :
    pcp028_evBoxOk 4
      ⟨3705, 3709, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_45 :
    pcp028_evBoxOk 4
      ⟨3709, 3713, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_46 :
    pcp028_evBoxOk 4
      ⟨3713, 3717, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_47 :
    pcp028_evBoxOk 4
      ⟨3717, 3721, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_48 :
    pcp028_evBoxOk 4
      ⟨3721, 3725, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_49 :
    pcp028_evBoxOk 4
      ⟨3725, 3729, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_50 :
    pcp028_evBoxOk 4
      ⟨3729, 3733, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_51 :
    pcp028_evBoxOk 4
      ⟨3733, 3737, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_52 :
    pcp028_evBoxOk 4
      ⟨3737, 3741, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_53 :
    pcp028_evBoxOk 4
      ⟨3741, 3745, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_54 :
    pcp028_evBoxOk 4
      ⟨3745, 3749, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_55 :
    pcp028_evBoxOk 4
      ⟨3749, 3753, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_56 :
    pcp028_evBoxOk 4
      ⟨3753, 3757, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_57 :
    pcp028_evBoxOk 4
      ⟨3757, 3761, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_58 :
    pcp028_evBoxOk 4
      ⟨3761, 3765, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_59 :
    pcp028_evBoxOk 4
      ⟨3765, 3769, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_60 :
    pcp028_evBoxOk 4
      ⟨3769, 3773, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_61 :
    pcp028_evBoxOk 4
      ⟨3773, 3777, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_62 :
    pcp028_evBoxOk 4
      ⟨3777, 3781, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_63 :
    pcp028_evBoxOk 4
      ⟨3781, 3785, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_64 :
    pcp028_evBoxOk 4
      ⟨3785, 3789, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_65 :
    pcp028_evBoxOk 4
      ⟨3789, 3793, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_66 :
    pcp028_evBoxOk 4
      ⟨3793, 3797, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_67 :
    pcp028_evBoxOk 4
      ⟨3797, 3801, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_68 :
    pcp028_evBoxOk 4
      ⟨3801, 3805, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_69 :
    pcp028_evBoxOk 4
      ⟨3805, 3809, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_70 :
    pcp028_evBoxOk 4
      ⟨3809, 3813, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_71 :
    pcp028_evBoxOk 4
      ⟨3813, 3817, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_72 :
    pcp028_evBoxOk 4
      ⟨3817, 3821, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_73 :
    pcp028_evBoxOk 4
      ⟨3821, 3825, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_74 :
    pcp028_evBoxOk 4
      ⟨3825, 3829, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_75 :
    pcp028_evBoxOk 4
      ⟨3829, 3833, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_76 :
    pcp028_evBoxOk 4
      ⟨3833, 3837, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_77 :
    pcp028_evBoxOk 4
      ⟨3837, 3841, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_78 :
    pcp028_evBoxOk 4
      ⟨3841, 3845, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_79 :
    pcp028_evBoxOk 4
      ⟨3845, 3849, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_80 :
    pcp028_evBoxOk 4
      ⟨3849, 3853, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_81 :
    pcp028_evBoxOk 4
      ⟨3853, 3857, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_82 :
    pcp028_evBoxOk 4
      ⟨3857, 3861, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_83 :
    pcp028_evBoxOk 4
      ⟨3861, 3865, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_84 :
    pcp028_evBoxOk 4
      ⟨3865, 3869, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_85 :
    pcp028_evBoxOk 4
      ⟨3869, 3873, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_86 :
    pcp028_evBoxOk 4
      ⟨3873, 3877, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_87 :
    pcp028_evBoxOk 4
      ⟨3877, 3881, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_88 :
    pcp028_evBoxOk 4
      ⟨3881, 3885, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_89 :
    pcp028_evBoxOk 4
      ⟨3885, 3889, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_90 :
    pcp028_evBoxOk 4
      ⟨3889, 3893, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_91 :
    pcp028_evBoxOk 4
      ⟨3893, 3897, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_92 :
    pcp028_evBoxOk 4
      ⟨3897, 3901, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_93 :
    pcp028_evBoxOk 4
      ⟨3901, 3905, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_94 :
    pcp028_evBoxOk 4
      ⟨3905, 3909, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_95 :
    pcp028_evBoxOk 4
      ⟨3909, 3913, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_96 :
    pcp028_evBoxOk 4
      ⟨3913, 3917, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_97 :
    pcp028_evBoxOk 4
      ⟨3917, 3921, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_98 :
    pcp028_evBoxOk 4
      ⟨3921, 3925, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_99 :
    pcp028_evBoxOk 4
      ⟨3925, 3929, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_100 :
    pcp028_evBoxOk 4
      ⟨3929, 3933, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_101 :
    pcp028_evBoxOk 4
      ⟨3933, 3937, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_102 :
    pcp028_evBoxOk 4
      ⟨3937, 3945, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_103 :
    pcp028_evBoxOk 4
      ⟨3945, 3953, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_104 :
    pcp028_evBoxOk 4
      ⟨3953, 3961, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_105 :
    pcp028_evBoxOk 4
      ⟨3961, 3969, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_106 :
    pcp028_evBoxOk 4
      ⟨3969, 3977, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_107 :
    pcp028_evBoxOk 4
      ⟨3977, 3985, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_108 :
    pcp028_evBoxOk 4
      ⟨3985, 3993, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_109 :
    pcp028_evBoxOk 4
      ⟨3993, 4001, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_110 :
    pcp028_evBoxOk 4
      ⟨4001, 4009, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_111 :
    pcp028_evBoxOk 4
      ⟨4009, 4017, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_112 :
    pcp028_evBoxOk 4
      ⟨4017, 4025, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_113 :
    pcp028_evBoxOk 4
      ⟨4025, 4033, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_114 :
    pcp028_evBoxOk 4
      ⟨4033, 4041, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_115 :
    pcp028_evBoxOk 4
      ⟨4041, 4049, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_116 :
    pcp028_evBoxOk 4
      ⟨4049, 4057, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_117 :
    pcp028_evBoxOk 4
      ⟨4057, 4065, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_118 :
    pcp028_evBoxOk 4
      ⟨4065, 4073, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_119 :
    pcp028_evBoxOk 4
      ⟨4073, 4081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_120 :
    pcp028_evBoxOk 4
      ⟨4081, 4089, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_121 :
    pcp028_evBoxOk 4
      ⟨4089, 4097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_122 :
    pcp028_evBoxOk 4
      ⟨4097, 4105, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_123 :
    pcp028_evBoxOk 4
      ⟨4105, 4113, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_124 :
    pcp028_evBoxOk 4
      ⟨4113, 4121, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_125 :
    pcp028_evBoxOk 4
      ⟨4121, 4129, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_126 :
    pcp028_evBoxOk 4
      ⟨4129, 4137, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_127 :
    pcp028_evBoxOk 4
      ⟨4137, 4145, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_128 :
    pcp028_evBoxOk 4
      ⟨4145, 4153, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_129 :
    pcp028_evBoxOk 4
      ⟨4153, 4161, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_130 :
    pcp028_evBoxOk 4
      ⟨4161, 4169, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_131 :
    pcp028_evBoxOk 4
      ⟨4169, 4177, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_132 :
    pcp028_evBoxOk 4
      ⟨4177, 4185, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_133 :
    pcp028_evBoxOk 4
      ⟨4185, 4193, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_134 :
    pcp028_evBoxOk 4
      ⟨4193, 4201, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_135 :
    pcp028_evBoxOk 4
      ⟨4201, 4209, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_136 :
    pcp028_evBoxOk 4
      ⟨4209, 4217, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_137 :
    pcp028_evBoxOk 4
      ⟨4217, 4225, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_138 :
    pcp028_evBoxOk 4
      ⟨4225, 4233, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_139 :
    pcp028_evBoxOk 4
      ⟨4233, 4241, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_140 :
    pcp028_evBoxOk 4
      ⟨4241, 4249, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_141 :
    pcp028_evBoxOk 4
      ⟨4249, 4257, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_142 :
    pcp028_evBoxOk 4
      ⟨4257, 4265, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_143 :
    pcp028_evBoxOk 4
      ⟨4265, 4273, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_144 :
    pcp028_evBoxOk 4
      ⟨4273, 4281, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_145 :
    pcp028_evBoxOk 4
      ⟨4281, 4289, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_146 :
    pcp028_evBoxOk 4
      ⟨4289, 4297, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_147 :
    pcp028_evBoxOk 4
      ⟨4297, 4305, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_148 :
    pcp028_evBoxOk 4
      ⟨4305, 4313, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_149 :
    pcp028_evBoxOk 4
      ⟨4313, 4321, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_150 :
    pcp028_evBoxOk 4
      ⟨4321, 4329, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_151 :
    pcp028_evBoxOk 4
      ⟨4329, 4337, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_152 :
    pcp028_evBoxOk 4
      ⟨4337, 4345, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_153 :
    pcp028_evBoxOk 4
      ⟨4345, 4353, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_154 :
    pcp028_evBoxOk 4
      ⟨4353, 4361, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_155 :
    pcp028_evBoxOk 4
      ⟨4361, 4369, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_156 :
    pcp028_evBoxOk 4
      ⟨4369, 4377, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_157 :
    pcp028_evBoxOk 4
      ⟨4377, 4385, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_158 :
    pcp028_evBoxOk 4
      ⟨4385, 4393, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_159 :
    pcp028_evBoxOk 4
      ⟨4393, 4401, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_160 :
    pcp028_evBoxOk 4
      ⟨4401, 4409, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_161 :
    pcp028_evBoxOk 4
      ⟨4409, 4417, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_162 :
    pcp028_evBoxOk 4
      ⟨4417, 4425, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_163 :
    pcp028_evBoxOk 4
      ⟨4425, 4433, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_164 :
    pcp028_evBoxOk 4
      ⟨4433, 4441, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_165 :
    pcp028_evBoxOk 4
      ⟨4441, 4449, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_166 :
    pcp028_evBoxOk 4
      ⟨4449, 4457, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_167 :
    pcp028_evBoxOk 4
      ⟨4457, 4465, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_168 :
    pcp028_evBoxOk 4
      ⟨4465, 4473, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_169 :
    pcp028_evBoxOk 4
      ⟨4473, 4481, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_170 :
    pcp028_evBoxOk 4
      ⟨4481, 4489, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_171 :
    pcp028_evBoxOk 4
      ⟨4489, 4497, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_172 :
    pcp028_evBoxOk 4
      ⟨4497, 4505, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_173 :
    pcp028_evBoxOk 4
      ⟨4505, 4513, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_174 :
    pcp028_evBoxOk 4
      ⟨4513, 4521, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_175 :
    pcp028_evBoxOk 4
      ⟨4521, 4529, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_176 :
    pcp028_evBoxOk 4
      ⟨4529, 4537, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_177 :
    pcp028_evBoxOk 4
      ⟨4537, 4545, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_178 :
    pcp028_evBoxOk 4
      ⟨4545, 4553, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_179 :
    pcp028_evBoxOk 4
      ⟨4553, 4561, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_180 :
    pcp028_evBoxOk 4
      ⟨4561, 4569, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_181 :
    pcp028_evBoxOk 4
      ⟨4569, 4577, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_182 :
    pcp028_evBoxOk 4
      ⟨4577, 4585, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_183 :
    pcp028_evBoxOk 4
      ⟨4585, 4593, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_184 :
    pcp028_evBoxOk 4
      ⟨4593, 4601, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_185 :
    pcp028_evBoxOk 4
      ⟨4601, 4609, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_186 :
    pcp028_evBoxOk 4
      ⟨4609, 4617, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_187 :
    pcp028_evBoxOk 4
      ⟨4617, 4625, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_188 :
    pcp028_evBoxOk 4
      ⟨4625, 4633, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_189 :
    pcp028_evBoxOk 4
      ⟨4633, 4641, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_190 :
    pcp028_evBoxOk 4
      ⟨4641, 4649, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_191 :
    pcp028_evBoxOk 4
      ⟨4649, 4657, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_192 :
    pcp028_evBoxOk 4
      ⟨4657, 4665, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_193 :
    pcp028_evBoxOk 4
      ⟨4665, 4673, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_194 :
    pcp028_evBoxOk 4
      ⟨4673, 4681, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_195 :
    pcp028_evBoxOk 4
      ⟨4681, 4689, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_196 :
    pcp028_evBoxOk 4
      ⟨4689, 4697, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_197 :
    pcp028_evBoxOk 4
      ⟨4697, 4705, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_198 :
    pcp028_evBoxOk 4
      ⟨4705, 4713, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_199 :
    pcp028_evBoxOk 4
      ⟨4713, 4721, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_200 :
    pcp028_evBoxOk 4
      ⟨4721, 4729, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_201 :
    pcp028_evBoxOk 4
      ⟨4729, 4737, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_202 :
    pcp028_evBoxOk 4
      ⟨4737, 4745, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_203 :
    pcp028_evBoxOk 4
      ⟨4745, 4753, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_204 :
    pcp028_evBoxOk 4
      ⟨4753, 4761, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_205 :
    pcp028_evBoxOk 4
      ⟨4761, 4769, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_206 :
    pcp028_evBoxOk 4
      ⟨4769, 4777, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_207 :
    pcp028_evBoxOk 4
      ⟨4777, 4785, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_208 :
    pcp028_evBoxOk 4
      ⟨4785, 4793, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_209 :
    pcp028_evBoxOk 4
      ⟨4793, 4801, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_210 :
    pcp028_evBoxOk 4
      ⟨4801, 4809, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_211 :
    pcp028_evBoxOk 4
      ⟨4809, 4817, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_212 :
    pcp028_evBoxOk 4
      ⟨4817, 4825, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_213 :
    pcp028_evBoxOk 4
      ⟨4825, 4833, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_214 :
    pcp028_evBoxOk 4
      ⟨4833, 4841, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_215 :
    pcp028_evBoxOk 4
      ⟨4841, 4849, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_216 :
    pcp028_evBoxOk 4
      ⟨4849, 4857, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_217 :
    pcp028_evBoxOk 4
      ⟨4857, 4865, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_218 :
    pcp028_evBoxOk 4
      ⟨4865, 4873, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_219 :
    pcp028_evBoxOk 4
      ⟨4873, 4881, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_220 :
    pcp028_evBoxOk 4
      ⟨4881, 4889, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_221 :
    pcp028_evBoxOk 4
      ⟨4889, 4897, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_222 :
    pcp028_evBoxOk 4
      ⟨4897, 4905, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_223 :
    pcp028_evBoxOk 4
      ⟨4905, 4913, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_224 :
    pcp028_evBoxOk 4
      ⟨4913, 4921, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_225 :
    pcp028_evBoxOk 4
      ⟨4921, 4929, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_226 :
    pcp028_evBoxOk 4
      ⟨4929, 4937, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_227 :
    pcp028_evBoxOk 4
      ⟨4937, 4945, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_228 :
    pcp028_evBoxOk 4
      ⟨4945, 4953, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_229 :
    pcp028_evBoxOk 4
      ⟨4953, 4961, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_230 :
    pcp028_evBoxOk 4
      ⟨4961, 4969, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_231 :
    pcp028_evBoxOk 4
      ⟨4969, 4977, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_232 :
    pcp028_evBoxOk 4
      ⟨4977, 4985, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_233 :
    pcp028_evBoxOk 4
      ⟨4985, 4993, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_234 :
    pcp028_evBoxOk 4
      ⟨4993, 5001, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_235 :
    pcp028_evBoxOk 4
      ⟨5001, 5009, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_236 :
    pcp028_evBoxOk 4
      ⟨5009, 5017, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_237 :
    pcp028_evBoxOk 4
      ⟨5017, 5025, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_238 :
    pcp028_evBoxOk 4
      ⟨5025, 5033, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_239 :
    pcp028_evBoxOk 4
      ⟨5033, 5041, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_240 :
    pcp028_evBoxOk 4
      ⟨5041, 5049, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_241 :
    pcp028_evBoxOk 4
      ⟨5049, 5057, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_242 :
    pcp028_evBoxOk 4
      ⟨5057, 5065, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_243 :
    pcp028_evBoxOk 4
      ⟨5065, 5073, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_244 :
    pcp028_evBoxOk 4
      ⟨5073, 5081, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_245 :
    pcp028_evBoxOk 4
      ⟨5081, 5089, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_246 :
    pcp028_evBoxOk 4
      ⟨5089, 5097, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_247 :
    pcp028_evBoxOk 4
      ⟨5097, 5105, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_248 :
    pcp028_evBoxOk 4
      ⟨5105, 5113, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_249 :
    pcp028_evBoxOk 4
      ⟨5113, 5121, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_250 :
    pcp028_evBoxOk 4
      ⟨5121, 5129, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_251 :
    pcp028_evBoxOk 4
      ⟨5129, 5137, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_252 :
    pcp028_evBoxOk 4
      ⟨5137, 5145, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_253 :
    pcp028_evBoxOk 4
      ⟨5145, 5153, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_254 :
    pcp028_evBoxOk 4
      ⟨5153, 5161, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_255 :
    pcp028_evBoxOk 4
      ⟨5161, 5169, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_256 :
    pcp028_evBoxOk 4
      ⟨5169, 5177, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_257 :
    pcp028_evBoxOk 4
      ⟨5177, 5185, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_258 :
    pcp028_evBoxOk 4
      ⟨5185, 5193, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_259 :
    pcp028_evBoxOk 4
      ⟨5193, 5201, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_260 :
    pcp028_evBoxOk 4
      ⟨5201, 5209, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_261 :
    pcp028_evBoxOk 4
      ⟨5209, 5217, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_262 :
    pcp028_evBoxOk 4
      ⟨5217, 5225, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_263 :
    pcp028_evBoxOk 4
      ⟨5225, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_264 :
    pcp028_evBoxOk 4
      ⟨5233, 5241, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_265 :
    pcp028_evBoxOk 4
      ⟨5241, 5249, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_266 :
    pcp028_evBoxOk 4
      ⟨5249, 5257, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_267 :
    pcp028_evBoxOk 4
      ⟨5257, 5265, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_268 :
    pcp028_evBoxOk 4
      ⟨5265, 5273, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_269 :
    pcp028_evBoxOk 4
      ⟨5273, 5281, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_270 :
    pcp028_evBoxOk 4
      ⟨5281, 5289, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_271 :
    pcp028_evBoxOk 4
      ⟨5289, 5305, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_272 :
    pcp028_evBoxOk 4
      ⟨5305, 5321, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_273 :
    pcp028_evBoxOk 4
      ⟨5321, 5337, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_274 :
    pcp028_evBoxOk 4
      ⟨5337, 5353, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_275 :
    pcp028_evBoxOk 4
      ⟨5353, 5369, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_276 :
    pcp028_evBoxOk 4
      ⟨5369, 5385, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_277 :
    pcp028_evBoxOk 4
      ⟨5385, 5401, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_278 :
    pcp028_evBoxOk 4
      ⟨5401, 5417, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_279 :
    pcp028_evBoxOk 4
      ⟨5417, 5433, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_280 :
    pcp028_evBoxOk 4
      ⟨5433, 5449, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_281 :
    pcp028_evBoxOk 4
      ⟨5449, 5465, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_282 :
    pcp028_evBoxOk 4
      ⟨5465, 5481, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_283 :
    pcp028_evBoxOk 4
      ⟨5481, 5497, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_284 :
    pcp028_evBoxOk 4
      ⟨5497, 5513, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_285 :
    pcp028_evBoxOk 4
      ⟨5513, 5529, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_286 :
    pcp028_evBoxOk 4
      ⟨5529, 5545, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_287 :
    pcp028_evBoxOk 4
      ⟨5545, 5561, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_288 :
    pcp028_evBoxOk 4
      ⟨5561, 5577, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_289 :
    pcp028_evBoxOk 4
      ⟨5577, 5593, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_290 :
    pcp028_evBoxOk 4
      ⟨5593, 5609, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_291 :
    pcp028_evBoxOk 4
      ⟨5609, 5625, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_292 :
    pcp028_evBoxOk 4
      ⟨5625, 5641, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_293 :
    pcp028_evBoxOk 4
      ⟨5641, 5657, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_294 :
    pcp028_evBoxOk 4
      ⟨5657, 5689, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_295 :
    pcp028_evBoxOk 4
      ⟨5689, 5721, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_296 :
    pcp028_evBoxOk 4
      ⟨5721, 5753, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_297 :
    pcp028_evBoxOk 4
      ⟨5753, 5785, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_298 :
    pcp028_evBoxOk 4
      ⟨5785, 5817, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_299 :
    pcp028_evBoxOk 4
      ⟨5817, 5849, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_300 :
    pcp028_evBoxOk 4
      ⟨5849, 5881, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_301 :
    pcp028_evBoxOk 4
      ⟨5881, 5913, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_302 :
    pcp028_evBoxOk 4
      ⟨5913, 5945, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_303 :
    pcp028_evBoxOk 4
      ⟨5945, 5977, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_304 :
    pcp028_evBoxOk 4
      ⟨5977, 6009, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_305 :
    pcp028_evBoxOk 4
      ⟨6009, 6041, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_306 :
    pcp028_evBoxOk 4
      ⟨6041, 6073, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_307 :
    pcp028_evBoxOk 4
      ⟨6073, 6105, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_308 :
    pcp028_evBoxOk 4
      ⟨6105, 6137, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_309 :
    pcp028_evBoxOk 4
      ⟨6137, 6169, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_310 :
    pcp028_evBoxOk 4
      ⟨6169, 6201, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_311 :
    pcp028_evBoxOk 4
      ⟨6201, 6233, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_312 :
    pcp028_evBoxOk 4
      ⟨6233, 6265, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_313 :
    pcp028_evBoxOk 4
      ⟨6265, 6297, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_314 :
    pcp028_evBoxOk 4
      ⟨6297, 6329, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_315 :
    pcp028_evBoxOk 4
      ⟨6329, 6361, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_316 :
    pcp028_evBoxOk 4
      ⟨6361, 6425, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_317 :
    pcp028_evBoxOk 4
      ⟨6425, 6489, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_318 :
    pcp028_evBoxOk 4
      ⟨6489, 6553, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_319 :
    pcp028_evBoxOk 4
      ⟨6553, 6617, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_320 :
    pcp028_evBoxOk 4
      ⟨6617, 6681, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_321 :
    pcp028_evBoxOk 4
      ⟨6681, 6745, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_322 :
    pcp028_evBoxOk 4
      ⟨6745, 6809, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_323 :
    pcp028_evBoxOk 4
      ⟨6809, 6873, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_324 :
    pcp028_evBoxOk 4
      ⟨6873, 6937, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_325 :
    pcp028_evBoxOk 4
      ⟨6937, 7001, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_326 :
    pcp028_evBoxOk 4
      ⟨7001, 7065, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_327 :
    pcp028_evBoxOk 4
      ⟨7065, 7129, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_328 :
    pcp028_evBoxOk 4
      ⟨7129, 7193, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_329 :
    pcp028_evBoxOk 4
      ⟨7193, 7257, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_330 :
    pcp028_evBoxOk 4
      ⟨7257, 7321, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_331 :
    pcp028_evBoxOk 4
      ⟨7321, 7385, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_332 :
    pcp028_evBoxOk 4
      ⟨7385, 7449, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_333 :
    pcp028_evBoxOk 4
      ⟨7449, 7513, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_334 :
    pcp028_evBoxOk 4
      ⟨7513, 7577, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_335 :
    pcp028_evBoxOk 4
      ⟨7577, 7641, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_336 :
    pcp028_evBoxOk 4
      ⟨7641, 7705, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_337 :
    pcp028_evBoxOk 4
      ⟨7705, 7833, 512, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_338 :
    pcp028_evBoxOk 4
      ⟨7833, 7961, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_339 :
    pcp028_evBoxOk 4
      ⟨7961, 8089, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_340 :
    pcp028_evBoxOk 4
      ⟨8089, 8217, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_341 :
    pcp028_evBoxOk 4
      ⟨8217, 8345, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_342 :
    pcp028_evBoxOk 4
      ⟨8345, 8473, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_343 :
    pcp028_evBoxOk 4
      ⟨8473, 8601, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_344 :
    pcp028_evBoxOk 4
      ⟨8601, 8729, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_345 :
    pcp028_evBoxOk 4
      ⟨8729, 8857, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_346 :
    pcp028_evBoxOk 4
      ⟨8857, 8985, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_347 :
    pcp028_evBoxOk 4
      ⟨8985, 9113, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_348 :
    pcp028_evBoxOk 4
      ⟨9113, 9241, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_349 :
    pcp028_evBoxOk 4
      ⟨9241, 9369, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_350 :
    pcp028_evBoxOk 4
      ⟨9369, 9497, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_351 :
    pcp028_evBoxOk 4
      ⟨9497, 9625, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_352 :
    pcp028_evBoxOk 4
      ⟨9625, 9753, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_353 :
    pcp028_evBoxOk 4
      ⟨9753, 9881, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_354 :
    pcp028_evBoxOk 4
      ⟨9881, 10009, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_355 :
    pcp028_evBoxOk 4
      ⟨10009, 10137, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_356 :
    pcp028_evBoxOk 4
      ⟨10137, 10265, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_357 :
    pcp028_evBoxOk 4
      ⟨10265, 10393, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_358 :
    pcp028_evBoxOk 4
      ⟨10393, 10649, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_359 :
    pcp028_evBoxOk 4
      ⟨10649, 10905, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_360 :
    pcp028_evBoxOk 4
      ⟨10905, 11161, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_361 :
    pcp028_evBoxOk 4
      ⟨11161, 11417, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_362 :
    pcp028_evBoxOk 4
      ⟨11417, 11673, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_363 :
    pcp028_evBoxOk 4
      ⟨11673, 11929, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_364 :
    pcp028_evBoxOk 4
      ⟨11929, 12185, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_365 :
    pcp028_evBoxOk 4
      ⟨12185, 12441, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_366 :
    pcp028_evBoxOk 4
      ⟨12441, 12697, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_367 :
    pcp028_evBoxOk 4
      ⟨12697, 12953, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_368 :
    pcp028_evBoxOk 4
      ⟨12953, 13209, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_369 :
    pcp028_evBoxOk 4
      ⟨13209, 13465, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_370 :
    pcp028_evBoxOk 4
      ⟨13465, 13721, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_371 :
    pcp028_evBoxOk 4
      ⟨13721, 13977, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_372 :
    pcp028_evBoxOk 4
      ⟨13977, 14233, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_373 :
    pcp028_evBoxOk 4
      ⟨14233, 14489, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_374 :
    pcp028_evBoxOk 4
      ⟨14489, 14745, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_375 :
    pcp028_evBoxOk 4
      ⟨14745, 15001, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_376 :
    pcp028_evBoxOk 4
      ⟨15001, 15257, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_377 :
    pcp028_evBoxOk 4
      ⟨15257, 15513, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_378 :
    pcp028_evBoxOk 4
      ⟨15513, 15769, 512, 9, 2, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_379 :
    pcp028_evBoxOk 4
      ⟨15769, 16281, 512, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_380 :
    pcp028_evBoxOk 4
      ⟨16281, 16793, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_381 :
    pcp028_evBoxOk 4
      ⟨16793, 17305, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_382 :
    pcp028_evBoxOk 4
      ⟨17305, 17817, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_383 :
    pcp028_evBoxOk 4
      ⟨17817, 18329, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_384 :
    pcp028_evBoxOk 4
      ⟨18329, 18841, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_385 :
    pcp028_evBoxOk 4
      ⟨18841, 19353, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_386 :
    pcp028_evBoxOk 4
      ⟨19353, 19865, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_387 :
    pcp028_evBoxOk 4
      ⟨19865, 20377, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_388 :
    pcp028_evBoxOk 4
      ⟨20377, 20889, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_389 :
    pcp028_evBoxOk 4
      ⟨20889, 21401, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_390 :
    pcp028_evBoxOk 4
      ⟨21401, 21913, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_391 :
    pcp028_evBoxOk 4
      ⟨21913, 22425, 512, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_392 :
    pcp028_evBoxOk 4
      ⟨22425, 22937, 512, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_393 :
    pcp028_evBoxOk 4
      ⟨22937, 23449, 512, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_394 :
    pcp028_evBoxOk 4
      ⟨23449, 23961, 512, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp028_ev4_s2_395 :
    pcp028_evBoxOk 4
      ⟨23961, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp028_ev4_s2_boxes_c0 : List EvenFastBox :=
  [⟨3602, 3603, 512, 25, 8, 2⟩, ⟨3603, 3604, 512, 25, 8, 2⟩, ⟨3604, 3605, 512, 25, 8, 2⟩,
   ⟨3605, 3607, 512, 25, 9, 2⟩, ⟨3607, 3609, 512, 25, 8, 2⟩, ⟨3609, 3611, 512, 25, 8, 2⟩,
   ⟨3611, 3613, 512, 25, 8, 2⟩, ⟨3613, 3615, 512, 25, 8, 2⟩, ⟨3615, 3617, 512, 25, 8, 2⟩,
   ⟨3617, 3619, 512, 25, 8, 2⟩, ⟨3619, 3621, 512, 25, 8, 2⟩, ⟨3621, 3623, 512, 25, 8, 2⟩,
   ⟨3623, 3625, 512, 25, 8, 2⟩, ⟨3625, 3627, 512, 25, 8, 2⟩, ⟨3627, 3629, 512, 25, 7, 2⟩,
   ⟨3629, 3631, 512, 25, 7, 2⟩, ⟨3631, 3633, 512, 25, 7, 2⟩, ⟨3633, 3635, 512, 25, 7, 2⟩,
   ⟨3635, 3637, 512, 25, 7, 2⟩, ⟨3637, 3639, 512, 25, 7, 2⟩, ⟨3639, 3641, 512, 25, 7, 2⟩,
   ⟨3641, 3643, 512, 25, 7, 2⟩, ⟨3643, 3645, 512, 25, 7, 2⟩, ⟨3645, 3647, 512, 25, 7, 2⟩,
   ⟨3647, 3649, 512, 25, 7, 2⟩, ⟨3649, 3651, 512, 25, 7, 2⟩, ⟨3651, 3653, 512, 25, 7, 2⟩,
   ⟨3653, 3655, 512, 25, 7, 2⟩, ⟨3655, 3657, 512, 25, 7, 2⟩, ⟨3657, 3659, 512, 25, 7, 2⟩,
   ⟨3659, 3661, 512, 25, 7, 2⟩, ⟨3661, 3663, 512, 25, 7, 2⟩, ⟨3663, 3665, 512, 25, 7, 2⟩,
   ⟨3665, 3667, 512, 25, 7, 2⟩, ⟨3667, 3669, 512, 25, 7, 2⟩, ⟨3669, 3673, 512, 21, 9, 2⟩,
   ⟨3673, 3677, 512, 21, 8, 2⟩, ⟨3677, 3681, 512, 21, 8, 2⟩, ⟨3681, 3685, 512, 21, 8, 2⟩,
   ⟨3685, 3689, 512, 21, 8, 2⟩, ⟨3689, 3693, 512, 21, 8, 2⟩, ⟨3693, 3697, 512, 21, 8, 2⟩,
   ⟨3697, 3701, 512, 21, 8, 2⟩, ⟨3701, 3705, 512, 21, 8, 2⟩, ⟨3705, 3709, 512, 21, 7, 2⟩,
   ⟨3709, 3713, 512, 21, 7, 2⟩, ⟨3713, 3717, 512, 21, 7, 2⟩, ⟨3717, 3721, 512, 21, 7, 2⟩,
   ⟨3721, 3725, 512, 21, 7, 2⟩, ⟨3725, 3729, 512, 21, 7, 2⟩, ⟨3729, 3733, 512, 21, 7, 2⟩,
   ⟨3733, 3737, 512, 21, 7, 2⟩, ⟨3737, 3741, 512, 21, 7, 2⟩, ⟨3741, 3745, 512, 21, 7, 2⟩,
   ⟨3745, 3749, 512, 21, 7, 2⟩, ⟨3749, 3753, 512, 21, 7, 2⟩, ⟨3753, 3757, 512, 21, 7, 2⟩,
   ⟨3757, 3761, 512, 21, 7, 2⟩, ⟨3761, 3765, 512, 21, 7, 2⟩, ⟨3765, 3769, 512, 21, 7, 2⟩]
def pcp028_ev4_s2_boxes_c1 : List EvenFastBox :=
  [⟨3769, 3773, 512, 21, 7, 2⟩, ⟨3773, 3777, 512, 21, 7, 2⟩, ⟨3777, 3781, 512, 21, 7, 2⟩,
   ⟨3781, 3785, 512, 21, 7, 2⟩, ⟨3785, 3789, 512, 21, 7, 2⟩, ⟨3789, 3793, 512, 21, 7, 2⟩,
   ⟨3793, 3797, 512, 21, 7, 2⟩, ⟨3797, 3801, 512, 21, 7, 2⟩, ⟨3801, 3805, 512, 21, 8, 1⟩,
   ⟨3805, 3809, 512, 21, 8, 1⟩, ⟨3809, 3813, 512, 21, 7, 1⟩, ⟨3813, 3817, 512, 21, 7, 1⟩,
   ⟨3817, 3821, 512, 21, 7, 1⟩, ⟨3821, 3825, 512, 21, 7, 1⟩, ⟨3825, 3829, 512, 21, 7, 1⟩,
   ⟨3829, 3833, 512, 21, 7, 1⟩, ⟨3833, 3837, 512, 21, 7, 1⟩, ⟨3837, 3841, 512, 21, 7, 1⟩,
   ⟨3841, 3845, 512, 21, 7, 1⟩, ⟨3845, 3849, 512, 21, 7, 1⟩, ⟨3849, 3853, 512, 21, 7, 1⟩,
   ⟨3853, 3857, 512, 21, 7, 1⟩, ⟨3857, 3861, 512, 21, 7, 1⟩, ⟨3861, 3865, 512, 21, 7, 1⟩,
   ⟨3865, 3869, 512, 21, 7, 1⟩, ⟨3869, 3873, 512, 21, 7, 1⟩, ⟨3873, 3877, 512, 21, 7, 1⟩,
   ⟨3877, 3881, 512, 21, 7, 1⟩, ⟨3881, 3885, 512, 21, 7, 1⟩, ⟨3885, 3889, 512, 21, 7, 1⟩,
   ⟨3889, 3893, 512, 21, 7, 1⟩, ⟨3893, 3897, 512, 21, 7, 1⟩, ⟨3897, 3901, 512, 21, 7, 1⟩,
   ⟨3901, 3905, 512, 21, 7, 1⟩, ⟨3905, 3909, 512, 21, 7, 1⟩, ⟨3909, 3913, 512, 21, 7, 1⟩,
   ⟨3913, 3917, 512, 21, 7, 1⟩, ⟨3917, 3921, 512, 21, 6, 1⟩, ⟨3921, 3925, 512, 21, 6, 1⟩,
   ⟨3925, 3929, 512, 21, 6, 1⟩, ⟨3929, 3933, 512, 21, 6, 1⟩, ⟨3933, 3937, 512, 21, 6, 1⟩,
   ⟨3937, 3945, 512, 21, 8, 2⟩, ⟨3945, 3953, 512, 21, 7, 2⟩, ⟨3953, 3961, 512, 21, 7, 2⟩,
   ⟨3961, 3969, 512, 21, 7, 2⟩, ⟨3969, 3977, 512, 21, 7, 2⟩, ⟨3977, 3985, 512, 21, 7, 2⟩,
   ⟨3985, 3993, 512, 21, 7, 2⟩, ⟨3993, 4001, 512, 21, 7, 2⟩, ⟨4001, 4009, 512, 21, 7, 2⟩,
   ⟨4009, 4017, 512, 21, 7, 2⟩, ⟨4017, 4025, 512, 21, 7, 1⟩, ⟨4025, 4033, 512, 21, 7, 1⟩,
   ⟨4033, 4041, 512, 21, 7, 1⟩, ⟨4041, 4049, 512, 21, 7, 1⟩, ⟨4049, 4057, 512, 21, 7, 1⟩,
   ⟨4057, 4065, 512, 21, 7, 1⟩, ⟨4065, 4073, 512, 21, 7, 1⟩, ⟨4073, 4081, 512, 21, 6, 1⟩]
def pcp028_ev4_s2_boxes_c2 : List EvenFastBox :=
  [⟨4081, 4089, 512, 21, 6, 1⟩, ⟨4089, 4097, 512, 21, 6, 1⟩, ⟨4097, 4105, 512, 20, 6, 1⟩,
   ⟨4105, 4113, 512, 20, 6, 1⟩, ⟨4113, 4121, 512, 20, 6, 1⟩, ⟨4121, 4129, 512, 20, 6, 1⟩,
   ⟨4129, 4137, 512, 20, 6, 1⟩, ⟨4137, 4145, 512, 20, 6, 1⟩, ⟨4145, 4153, 512, 20, 6, 1⟩,
   ⟨4153, 4161, 512, 20, 6, 1⟩, ⟨4161, 4169, 512, 20, 6, 1⟩, ⟨4169, 4177, 512, 20, 6, 1⟩,
   ⟨4177, 4185, 512, 20, 6, 1⟩, ⟨4185, 4193, 512, 20, 6, 1⟩, ⟨4193, 4201, 512, 20, 6, 1⟩,
   ⟨4201, 4209, 512, 20, 6, 1⟩, ⟨4209, 4217, 512, 20, 6, 1⟩, ⟨4217, 4225, 512, 20, 6, 1⟩,
   ⟨4225, 4233, 512, 20, 6, 1⟩, ⟨4233, 4241, 512, 20, 6, 1⟩, ⟨4241, 4249, 512, 20, 6, 1⟩,
   ⟨4249, 4257, 512, 20, 6, 1⟩, ⟨4257, 4265, 512, 20, 6, 1⟩, ⟨4265, 4273, 512, 20, 6, 1⟩,
   ⟨4273, 4281, 512, 20, 6, 1⟩, ⟨4281, 4289, 512, 20, 6, 1⟩, ⟨4289, 4297, 512, 20, 6, 1⟩,
   ⟨4297, 4305, 512, 20, 6, 1⟩, ⟨4305, 4313, 512, 20, 6, 1⟩, ⟨4313, 4321, 512, 20, 6, 1⟩,
   ⟨4321, 4329, 512, 20, 6, 1⟩, ⟨4329, 4337, 512, 20, 6, 1⟩, ⟨4337, 4345, 512, 20, 6, 1⟩,
   ⟨4345, 4353, 512, 20, 6, 1⟩, ⟨4353, 4361, 512, 20, 6, 1⟩, ⟨4361, 4369, 512, 20, 6, 1⟩,
   ⟨4369, 4377, 512, 20, 6, 1⟩, ⟨4377, 4385, 512, 20, 6, 1⟩, ⟨4385, 4393, 512, 20, 6, 1⟩,
   ⟨4393, 4401, 512, 20, 6, 1⟩, ⟨4401, 4409, 512, 20, 6, 1⟩, ⟨4409, 4417, 512, 20, 6, 1⟩,
   ⟨4417, 4425, 512, 20, 6, 1⟩, ⟨4425, 4433, 512, 20, 6, 1⟩, ⟨4433, 4441, 512, 20, 6, 1⟩,
   ⟨4441, 4449, 512, 20, 6, 1⟩, ⟨4449, 4457, 512, 20, 6, 1⟩, ⟨4457, 4465, 512, 20, 6, 1⟩,
   ⟨4465, 4473, 512, 20, 6, 1⟩, ⟨4473, 4481, 512, 20, 6, 1⟩, ⟨4481, 4489, 512, 20, 6, 1⟩,
   ⟨4489, 4497, 512, 20, 6, 1⟩, ⟨4497, 4505, 512, 20, 6, 1⟩, ⟨4505, 4513, 512, 20, 6, 1⟩,
   ⟨4513, 4521, 512, 20, 6, 1⟩, ⟨4521, 4529, 512, 20, 6, 1⟩, ⟨4529, 4537, 512, 20, 6, 1⟩,
   ⟨4537, 4545, 512, 20, 6, 1⟩, ⟨4545, 4553, 512, 20, 6, 1⟩, ⟨4553, 4561, 512, 20, 6, 1⟩]
def pcp028_ev4_s2_boxes_c3 : List EvenFastBox :=
  [⟨4561, 4569, 512, 20, 6, 1⟩, ⟨4569, 4577, 512, 20, 6, 1⟩, ⟨4577, 4585, 512, 20, 6, 1⟩,
   ⟨4585, 4593, 512, 20, 6, 1⟩, ⟨4593, 4601, 512, 20, 6, 1⟩, ⟨4601, 4609, 512, 20, 6, 1⟩,
   ⟨4609, 4617, 512, 20, 6, 1⟩, ⟨4617, 4625, 512, 20, 6, 1⟩, ⟨4625, 4633, 512, 20, 6, 1⟩,
   ⟨4633, 4641, 512, 20, 6, 1⟩, ⟨4641, 4649, 512, 20, 6, 1⟩, ⟨4649, 4657, 512, 20, 6, 1⟩,
   ⟨4657, 4665, 512, 20, 6, 1⟩, ⟨4665, 4673, 512, 20, 6, 1⟩, ⟨4673, 4681, 512, 20, 6, 1⟩,
   ⟨4681, 4689, 512, 20, 6, 1⟩, ⟨4689, 4697, 512, 20, 6, 1⟩, ⟨4697, 4705, 512, 20, 6, 1⟩,
   ⟨4705, 4713, 512, 20, 6, 1⟩, ⟨4713, 4721, 512, 20, 6, 1⟩, ⟨4721, 4729, 512, 20, 6, 1⟩,
   ⟨4729, 4737, 512, 20, 6, 1⟩, ⟨4737, 4745, 512, 20, 6, 1⟩, ⟨4745, 4753, 512, 20, 6, 1⟩,
   ⟨4753, 4761, 512, 20, 6, 1⟩, ⟨4761, 4769, 512, 20, 6, 1⟩, ⟨4769, 4777, 512, 20, 6, 1⟩,
   ⟨4777, 4785, 512, 20, 6, 1⟩, ⟨4785, 4793, 512, 20, 6, 1⟩, ⟨4793, 4801, 512, 20, 6, 1⟩,
   ⟨4801, 4809, 512, 20, 6, 1⟩, ⟨4809, 4817, 512, 20, 6, 1⟩, ⟨4817, 4825, 512, 20, 6, 1⟩,
   ⟨4825, 4833, 512, 20, 6, 1⟩, ⟨4833, 4841, 512, 20, 6, 1⟩, ⟨4841, 4849, 512, 20, 6, 1⟩,
   ⟨4849, 4857, 512, 20, 6, 1⟩, ⟨4857, 4865, 512, 20, 6, 1⟩, ⟨4865, 4873, 512, 20, 6, 1⟩,
   ⟨4873, 4881, 512, 20, 6, 1⟩, ⟨4881, 4889, 512, 20, 6, 1⟩, ⟨4889, 4897, 512, 20, 6, 1⟩,
   ⟨4897, 4905, 512, 20, 6, 1⟩, ⟨4905, 4913, 512, 20, 6, 1⟩, ⟨4913, 4921, 512, 20, 6, 1⟩,
   ⟨4921, 4929, 512, 20, 6, 1⟩, ⟨4929, 4937, 512, 20, 6, 1⟩, ⟨4937, 4945, 512, 20, 6, 1⟩,
   ⟨4945, 4953, 512, 20, 6, 1⟩, ⟨4953, 4961, 512, 20, 6, 1⟩, ⟨4961, 4969, 512, 20, 6, 1⟩,
   ⟨4969, 4977, 512, 20, 6, 1⟩, ⟨4977, 4985, 512, 20, 6, 1⟩, ⟨4985, 4993, 512, 20, 6, 1⟩,
   ⟨4993, 5001, 512, 20, 6, 1⟩, ⟨5001, 5009, 512, 20, 6, 1⟩, ⟨5009, 5017, 512, 20, 6, 1⟩,
   ⟨5017, 5025, 512, 20, 6, 1⟩, ⟨5025, 5033, 512, 20, 6, 1⟩, ⟨5033, 5041, 512, 20, 6, 1⟩]
def pcp028_ev4_s2_boxes_c4 : List EvenFastBox :=
  [⟨5041, 5049, 512, 20, 6, 1⟩, ⟨5049, 5057, 512, 20, 6, 1⟩, ⟨5057, 5065, 512, 20, 6, 1⟩,
   ⟨5065, 5073, 512, 20, 6, 1⟩, ⟨5073, 5081, 512, 20, 6, 1⟩, ⟨5081, 5089, 512, 20, 6, 1⟩,
   ⟨5089, 5097, 512, 20, 6, 1⟩, ⟨5097, 5105, 512, 20, 6, 1⟩, ⟨5105, 5113, 512, 20, 6, 1⟩,
   ⟨5113, 5121, 512, 20, 6, 1⟩, ⟨5121, 5129, 512, 19, 6, 1⟩, ⟨5129, 5137, 512, 19, 6, 1⟩,
   ⟨5137, 5145, 512, 19, 6, 1⟩, ⟨5145, 5153, 512, 19, 6, 1⟩, ⟨5153, 5161, 512, 19, 6, 1⟩,
   ⟨5161, 5169, 512, 19, 6, 1⟩, ⟨5169, 5177, 512, 19, 6, 1⟩, ⟨5177, 5185, 512, 19, 6, 1⟩,
   ⟨5185, 5193, 512, 19, 6, 1⟩, ⟨5193, 5201, 512, 19, 6, 1⟩, ⟨5201, 5209, 512, 19, 6, 1⟩,
   ⟨5209, 5217, 512, 19, 6, 1⟩, ⟨5217, 5225, 512, 19, 6, 1⟩, ⟨5225, 5233, 512, 19, 6, 1⟩,
   ⟨5233, 5241, 512, 19, 6, 1⟩, ⟨5241, 5249, 512, 19, 6, 1⟩, ⟨5249, 5257, 512, 19, 5, 1⟩,
   ⟨5257, 5265, 512, 19, 5, 1⟩, ⟨5265, 5273, 512, 19, 5, 1⟩, ⟨5273, 5281, 512, 19, 5, 1⟩,
   ⟨5281, 5289, 512, 19, 5, 1⟩, ⟨5289, 5305, 512, 19, 7, 2⟩, ⟨5305, 5321, 512, 19, 7, 1⟩,
   ⟨5321, 5337, 512, 19, 6, 1⟩, ⟨5337, 5353, 512, 19, 6, 1⟩, ⟨5353, 5369, 512, 19, 6, 1⟩,
   ⟨5369, 5385, 512, 19, 6, 1⟩, ⟨5385, 5401, 512, 19, 5, 1⟩, ⟨5401, 5417, 512, 19, 5, 1⟩,
   ⟨5417, 5433, 512, 19, 5, 1⟩, ⟨5433, 5449, 512, 19, 5, 1⟩, ⟨5449, 5465, 512, 19, 5, 1⟩,
   ⟨5465, 5481, 512, 19, 5, 1⟩, ⟨5481, 5497, 512, 19, 5, 1⟩, ⟨5497, 5513, 512, 19, 5, 1⟩,
   ⟨5513, 5529, 512, 19, 5, 1⟩, ⟨5529, 5545, 512, 19, 5, 1⟩, ⟨5545, 5561, 512, 19, 5, 1⟩,
   ⟨5561, 5577, 512, 19, 5, 1⟩, ⟨5577, 5593, 512, 19, 5, 1⟩, ⟨5593, 5609, 512, 19, 5, 1⟩,
   ⟨5609, 5625, 512, 19, 5, 1⟩, ⟨5625, 5641, 512, 19, 5, 1⟩, ⟨5641, 5657, 512, 19, 5, 1⟩,
   ⟨5657, 5689, 512, 19, 6, 2⟩, ⟨5689, 5721, 512, 19, 5, 1⟩, ⟨5721, 5753, 512, 19, 5, 1⟩,
   ⟨5753, 5785, 512, 19, 5, 1⟩, ⟨5785, 5817, 512, 19, 5, 1⟩, ⟨5817, 5849, 512, 19, 5, 1⟩]
def pcp028_ev4_s2_boxes_c5 : List EvenFastBox :=
  [⟨5849, 5881, 512, 19, 5, 1⟩, ⟨5881, 5913, 512, 19, 5, 1⟩, ⟨5913, 5945, 512, 19, 4, 1⟩,
   ⟨5945, 5977, 512, 19, 4, 1⟩, ⟨5977, 6009, 512, 19, 4, 1⟩, ⟨6009, 6041, 512, 19, 4, 1⟩,
   ⟨6041, 6073, 512, 19, 4, 1⟩, ⟨6073, 6105, 512, 19, 4, 1⟩, ⟨6105, 6137, 512, 19, 4, 1⟩,
   ⟨6137, 6169, 512, 19, 4, 1⟩, ⟨6169, 6201, 512, 18, 4, 1⟩, ⟨6201, 6233, 512, 18, 4, 1⟩,
   ⟨6233, 6265, 512, 18, 4, 1⟩, ⟨6265, 6297, 512, 18, 4, 1⟩, ⟨6297, 6329, 512, 18, 4, 1⟩,
   ⟨6329, 6361, 512, 18, 4, 1⟩, ⟨6361, 6425, 512, 18, 5, 1⟩, ⟨6425, 6489, 512, 18, 5, 1⟩,
   ⟨6489, 6553, 512, 18, 4, 1⟩, ⟨6553, 6617, 512, 18, 4, 1⟩, ⟨6617, 6681, 512, 18, 4, 1⟩,
   ⟨6681, 6745, 512, 18, 4, 1⟩, ⟨6745, 6809, 512, 18, 4, 1⟩, ⟨6809, 6873, 512, 18, 4, 1⟩,
   ⟨6873, 6937, 512, 18, 4, 1⟩, ⟨6937, 7001, 512, 18, 4, 1⟩, ⟨7001, 7065, 512, 18, 4, 1⟩,
   ⟨7065, 7129, 512, 18, 4, 1⟩, ⟨7129, 7193, 512, 18, 4, 1⟩, ⟨7193, 7257, 512, 17, 4, 1⟩,
   ⟨7257, 7321, 512, 17, 4, 1⟩, ⟨7321, 7385, 512, 17, 3, 1⟩, ⟨7385, 7449, 512, 17, 3, 1⟩,
   ⟨7449, 7513, 512, 17, 3, 1⟩, ⟨7513, 7577, 512, 17, 3, 1⟩, ⟨7577, 7641, 512, 17, 3, 1⟩,
   ⟨7641, 7705, 512, 17, 3, 1⟩, ⟨7705, 7833, 512, 17, 5, 1⟩, ⟨7833, 7961, 512, 17, 4, 1⟩,
   ⟨7961, 8089, 512, 17, 4, 1⟩, ⟨8089, 8217, 512, 17, 4, 1⟩, ⟨8217, 8345, 512, 16, 4, 1⟩,
   ⟨8345, 8473, 512, 16, 4, 1⟩, ⟨8473, 8601, 512, 16, 3, 1⟩, ⟨8601, 8729, 512, 16, 3, 1⟩,
   ⟨8729, 8857, 512, 16, 3, 1⟩, ⟨8857, 8985, 512, 16, 3, 1⟩, ⟨8985, 9113, 512, 16, 3, 1⟩,
   ⟨9113, 9241, 512, 16, 3, 1⟩, ⟨9241, 9369, 512, 15, 3, 1⟩, ⟨9369, 9497, 512, 15, 3, 1⟩,
   ⟨9497, 9625, 512, 15, 3, 1⟩, ⟨9625, 9753, 512, 15, 3, 1⟩, ⟨9753, 9881, 512, 15, 3, 1⟩,
   ⟨9881, 10009, 512, 15, 3, 1⟩, ⟨10009, 10137, 512, 15, 3, 1⟩, ⟨10137, 10265, 512, 15, 3, 1⟩,
   ⟨10265, 10393, 512, 14, 3, 1⟩, ⟨10393, 10649, 512, 14, 4, 1⟩, ⟨10649, 10905, 512, 14, 4, 1⟩]
def pcp028_ev4_s2_boxes_c6 : List EvenFastBox :=
  [⟨10905, 11161, 512, 14, 3, 1⟩, ⟨11161, 11417, 512, 14, 3, 1⟩, ⟨11417, 11673, 512, 13, 3, 1⟩,
   ⟨11673, 11929, 512, 13, 3, 1⟩, ⟨11929, 12185, 512, 13, 3, 1⟩, ⟨12185, 12441, 512, 13, 3, 1⟩,
   ⟨12441, 12697, 512, 12, 3, 1⟩, ⟨12697, 12953, 512, 12, 3, 1⟩, ⟨12953, 13209, 512, 12, 3, 1⟩,
   ⟨13209, 13465, 512, 12, 3, 1⟩, ⟨13465, 13721, 512, 11, 3, 1⟩, ⟨13721, 13977, 512, 11, 3, 1⟩,
   ⟨13977, 14233, 512, 11, 3, 1⟩, ⟨14233, 14489, 512, 11, 3, 1⟩, ⟨14489, 14745, 512, 10, 3, 1⟩,
   ⟨14745, 15001, 512, 10, 3, 1⟩, ⟨15001, 15257, 512, 10, 3, 1⟩, ⟨15257, 15513, 512, 10, 3, 1⟩,
   ⟨15513, 15769, 512, 9, 2, 1⟩, ⟨15769, 16281, 512, 9, 4, 1⟩, ⟨16281, 16793, 512, 9, 3, 1⟩,
   ⟨16793, 17305, 512, 8, 3, 1⟩, ⟨17305, 17817, 512, 8, 3, 1⟩, ⟨17817, 18329, 512, 7, 3, 1⟩,
   ⟨18329, 18841, 512, 7, 3, 1⟩, ⟨18841, 19353, 512, 6, 3, 1⟩, ⟨19353, 19865, 512, 6, 3, 1⟩,
   ⟨19865, 20377, 512, 5, 3, 1⟩, ⟨20377, 20889, 512, 5, 3, 1⟩, ⟨20889, 21401, 512, 4, 3, 1⟩,
   ⟨21401, 21913, 512, 4, 3, 1⟩, ⟨21913, 22425, 512, 3, 3, 1⟩, ⟨22425, 22937, 512, 3, 3, 0⟩,
   ⟨22937, 23449, 512, 2, 2, 0⟩, ⟨23449, 23961, 512, 2, 2, 0⟩, ⟨23961, 24576, 512, 1, 1, 0⟩]
def pcp028_ev4_s2_boxes : List EvenFastBox :=
  pcp028_ev4_s2_boxes_c0 ++ pcp028_ev4_s2_boxes_c1 ++ pcp028_ev4_s2_boxes_c2 ++
  pcp028_ev4_s2_boxes_c3 ++ pcp028_ev4_s2_boxes_c4 ++ pcp028_ev4_s2_boxes_c5 ++
  pcp028_ev4_s2_boxes_c6
private theorem pcp028_ev4_s2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      3769 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      3602 512 (pcp028_ev4_s2_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_59 <|
  hr
private theorem pcp028_ev4_s2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      4081 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      3769 512 (pcp028_ev4_s2_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_119 <|
  hr
private theorem pcp028_ev4_s2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      4561 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      4081 512 (pcp028_ev4_s2_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_179 <|
  hr
private theorem pcp028_ev4_s2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      5041 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      4561 512 (pcp028_ev4_s2_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_239 <|
  hr
private theorem pcp028_ev4_s2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      5849 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      5041 512 (pcp028_ev4_s2_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_299 <|
  hr
private theorem pcp028_ev4_s2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      10905 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      5849 512 (pcp028_ev4_s2_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_359 <|
  hr
private theorem pcp028_ev4_s2_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      10905 512 pcp028_ev4_s2_boxes_c6 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp028_ev4_s2_395 <|
  checkEvenSegFast_nil (by decide)
theorem pcp028_ev4_s2_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp028_m11 pcp028_m12 pcp028_m22
      pcp028_m11Col pcp028_m12Col pcp028_m22Col
      pcp028_hsI pcp028_hσI pcp028_heI
      4 48 1 24576 512
      3602 512 pcp028_ev4_s2_boxes = true :=
  pcp028_ev4_s2_ok_s0 <|
  pcp028_ev4_s2_ok_s1 <|
  pcp028_ev4_s2_ok_s2 <|
  pcp028_ev4_s2_ok_s3 <|
  pcp028_ev4_s2_ok_s4 <|
  pcp028_ev4_s2_ok_s5 <|
  pcp028_ev4_s2_ok_last

theorem pcp028_ev4_s2 :
    OnRect 1030 1034 2705 2720 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 4
        3602 512 24576 512) :=
  pcp028_evenSeg 4 3602 512 (by decide) 24576 512 (by decide)
    pcp028_ev4_s2_boxes rfl pcp028_ev4_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
