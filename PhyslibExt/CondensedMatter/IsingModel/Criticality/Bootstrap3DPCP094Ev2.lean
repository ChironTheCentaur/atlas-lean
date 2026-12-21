/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Even Continuum Chunk 2 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_ev4_s0_0 :
    pcp094_evBoxOk 4
      ⟨640, 641, 128, 22, 6, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_1 :
    pcp094_evBoxOk 4
      ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_2 :
    pcp094_evBoxOk 4
      ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_3 :
    pcp094_evBoxOk 4
      ⟨647, 651, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_4 :
    pcp094_evBoxOk 4
      ⟨651, 655, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_5 :
    pcp094_evBoxOk 4
      ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_6 :
    pcp094_evBoxOk 4
      ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_7 :
    pcp094_evBoxOk 4
      ⟨659, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_8 :
    pcp094_evBoxOk 4
      ⟨661, 663, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_9 :
    pcp094_evBoxOk 4
      ⟨663, 665, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_10 :
    pcp094_evBoxOk 4
      ⟨665, 666, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_11 :
    pcp094_evBoxOk 4
      ⟨666, 667, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_12 :
    pcp094_evBoxOk 4
      ⟨1334, 1335, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_13 :
    pcp094_evBoxOk 4
      ⟨1335, 1336, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_14 :
    pcp094_evBoxOk 4
      ⟨2672, 2673, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s0_15 :
    pcp094_evBoxOk 4
      ⟨2673, 2674, 512, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp094_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 6, 2⟩, ⟨641, 643, 128, 22, 6, 1⟩, ⟨643, 647, 128, 22, 6, 1⟩,
   ⟨647, 651, 128, 22, 7, 1⟩, ⟨651, 655, 128, 22, 8, 2⟩, ⟨655, 657, 128, 22, 6, 1⟩,
   ⟨657, 659, 128, 22, 6, 1⟩, ⟨659, 661, 128, 22, 7, 1⟩, ⟨661, 663, 128, 22, 7, 2⟩,
   ⟨663, 665, 128, 22, 8, 2⟩, ⟨665, 666, 128, 22, 8, 1⟩, ⟨666, 667, 128, 22, 7, 2⟩,
   ⟨1334, 1335, 256, 26, 7, 2⟩, ⟨1335, 1336, 256, 26, 8, 2⟩, ⟨2672, 2673, 512, 26, 8, 2⟩,
   ⟨2673, 2674, 512, 26, 9, 2⟩]
theorem pcp094_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 2674 512 640 128 pcp094_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp094_ev4_s0 :
    OnRect 1021 1024 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 4
        640 128 2674 512) :=
  pcp094_evenSeg 4 640 128 (by decide) 2674 512 (by decide)
    pcp094_ev4_s0_boxes rfl pcp094_ev4_s0_ok

theorem pcp094_ev4_s1_0 :
    pcp094_evBoxOk 4
      ⟨2706, 2707, 512, 26, 9, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_1 :
    pcp094_evBoxOk 4
      ⟨2707, 2709, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_2 :
    pcp094_evBoxOk 4
      ⟨2709, 2711, 512, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_3 :
    pcp094_evBoxOk 4
      ⟨2711, 2715, 512, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_4 :
    pcp094_evBoxOk 4
      ⟨2715, 2719, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_5 :
    pcp094_evBoxOk 4
      ⟨2719, 2723, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_6 :
    pcp094_evBoxOk 4
      ⟨2723, 2727, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_7 :
    pcp094_evBoxOk 4
      ⟨2727, 2735, 512, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_8 :
    pcp094_evBoxOk 4
      ⟨2735, 2743, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_9 :
    pcp094_evBoxOk 4
      ⟨2743, 2751, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_10 :
    pcp094_evBoxOk 4
      ⟨2751, 2759, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_11 :
    pcp094_evBoxOk 4
      ⟨2759, 2767, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_12 :
    pcp094_evBoxOk 4
      ⟨2767, 2775, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_13 :
    pcp094_evBoxOk 4
      ⟨2775, 2783, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_14 :
    pcp094_evBoxOk 4
      ⟨2783, 2791, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_15 :
    pcp094_evBoxOk 4
      ⟨2791, 2807, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_16 :
    pcp094_evBoxOk 4
      ⟨2807, 2823, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_17 :
    pcp094_evBoxOk 4
      ⟨2823, 2839, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_18 :
    pcp094_evBoxOk 4
      ⟨2839, 2855, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_19 :
    pcp094_evBoxOk 4
      ⟨2855, 2871, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_20 :
    pcp094_evBoxOk 4
      ⟨2871, 2887, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_21 :
    pcp094_evBoxOk 4
      ⟨2887, 2903, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_22 :
    pcp094_evBoxOk 4
      ⟨2903, 2919, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_23 :
    pcp094_evBoxOk 4
      ⟨2919, 2935, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_24 :
    pcp094_evBoxOk 4
      ⟨2935, 2951, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_25 :
    pcp094_evBoxOk 4
      ⟨2951, 2967, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_26 :
    pcp094_evBoxOk 4
      ⟨2967, 2983, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_27 :
    pcp094_evBoxOk 4
      ⟨2983, 2999, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_28 :
    pcp094_evBoxOk 4
      ⟨2999, 3015, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_29 :
    pcp094_evBoxOk 4
      ⟨3015, 3031, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_30 :
    pcp094_evBoxOk 4
      ⟨3031, 3047, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_31 :
    pcp094_evBoxOk 4
      ⟨3047, 3063, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_32 :
    pcp094_evBoxOk 4
      ⟨3063, 3079, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_33 :
    pcp094_evBoxOk 4
      ⟨3079, 3095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_34 :
    pcp094_evBoxOk 4
      ⟨3095, 3111, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_35 :
    pcp094_evBoxOk 4
      ⟨3111, 3127, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_36 :
    pcp094_evBoxOk 4
      ⟨3127, 3143, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_37 :
    pcp094_evBoxOk 4
      ⟨3143, 3159, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_38 :
    pcp094_evBoxOk 4
      ⟨3159, 3175, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_39 :
    pcp094_evBoxOk 4
      ⟨3175, 3191, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_40 :
    pcp094_evBoxOk 4
      ⟨3191, 3207, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_41 :
    pcp094_evBoxOk 4
      ⟨3207, 3223, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_42 :
    pcp094_evBoxOk 4
      ⟨3223, 3239, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_43 :
    pcp094_evBoxOk 4
      ⟨3239, 3255, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_44 :
    pcp094_evBoxOk 4
      ⟨3255, 3271, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_45 :
    pcp094_evBoxOk 4
      ⟨3271, 3287, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_46 :
    pcp094_evBoxOk 4
      ⟨3287, 3303, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_47 :
    pcp094_evBoxOk 4
      ⟨3303, 3319, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_48 :
    pcp094_evBoxOk 4
      ⟨3319, 3335, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_49 :
    pcp094_evBoxOk 4
      ⟨3335, 3351, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_50 :
    pcp094_evBoxOk 4
      ⟨3351, 3367, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_51 :
    pcp094_evBoxOk 4
      ⟨3367, 3383, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_52 :
    pcp094_evBoxOk 4
      ⟨3383, 3399, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_53 :
    pcp094_evBoxOk 4
      ⟨3399, 3415, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_54 :
    pcp094_evBoxOk 4
      ⟨3415, 3431, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_55 :
    pcp094_evBoxOk 4
      ⟨3431, 3447, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_56 :
    pcp094_evBoxOk 4
      ⟨3447, 3463, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_57 :
    pcp094_evBoxOk 4
      ⟨3463, 3479, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_58 :
    pcp094_evBoxOk 4
      ⟨3479, 3495, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_59 :
    pcp094_evBoxOk 4
      ⟨3495, 3511, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_60 :
    pcp094_evBoxOk 4
      ⟨3511, 3527, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_61 :
    pcp094_evBoxOk 4
      ⟨3527, 3543, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_62 :
    pcp094_evBoxOk 4
      ⟨3543, 3559, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_63 :
    pcp094_evBoxOk 4
      ⟨3559, 3575, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_64 :
    pcp094_evBoxOk 4
      ⟨3575, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_65 :
    pcp094_evBoxOk 4
      ⟨3591, 3607, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_66 :
    pcp094_evBoxOk 4
      ⟨3607, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_67 :
    pcp094_evBoxOk 4
      ⟨3623, 3639, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_68 :
    pcp094_evBoxOk 4
      ⟨3639, 3655, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_69 :
    pcp094_evBoxOk 4
      ⟨3655, 3671, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_70 :
    pcp094_evBoxOk 4
      ⟨3671, 3687, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_71 :
    pcp094_evBoxOk 4
      ⟨3687, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_72 :
    pcp094_evBoxOk 4
      ⟨3703, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_73 :
    pcp094_evBoxOk 4
      ⟨3719, 3735, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_74 :
    pcp094_evBoxOk 4
      ⟨3735, 3751, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_75 :
    pcp094_evBoxOk 4
      ⟨3751, 3767, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_76 :
    pcp094_evBoxOk 4
      ⟨3767, 3783, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_77 :
    pcp094_evBoxOk 4
      ⟨3783, 3799, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_78 :
    pcp094_evBoxOk 4
      ⟨3799, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_79 :
    pcp094_evBoxOk 4
      ⟨3815, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_80 :
    pcp094_evBoxOk 4
      ⟨3831, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_81 :
    pcp094_evBoxOk 4
      ⟨3847, 3863, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_82 :
    pcp094_evBoxOk 4
      ⟨3863, 3879, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_83 :
    pcp094_evBoxOk 4
      ⟨3879, 3895, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_84 :
    pcp094_evBoxOk 4
      ⟨3895, 3911, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_85 :
    pcp094_evBoxOk 4
      ⟨3911, 3927, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_86 :
    pcp094_evBoxOk 4
      ⟨3927, 3943, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_87 :
    pcp094_evBoxOk 4
      ⟨3943, 3959, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_88 :
    pcp094_evBoxOk 4
      ⟨3959, 3975, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_89 :
    pcp094_evBoxOk 4
      ⟨3975, 3991, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_90 :
    pcp094_evBoxOk 4
      ⟨3991, 4007, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_91 :
    pcp094_evBoxOk 4
      ⟨4007, 4023, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_92 :
    pcp094_evBoxOk 4
      ⟨4023, 4039, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_93 :
    pcp094_evBoxOk 4
      ⟨4039, 4055, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_94 :
    pcp094_evBoxOk 4
      ⟨4055, 4071, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_95 :
    pcp094_evBoxOk 4
      ⟨4071, 4087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_96 :
    pcp094_evBoxOk 4
      ⟨4087, 4103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_97 :
    pcp094_evBoxOk 4
      ⟨4103, 4119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_98 :
    pcp094_evBoxOk 4
      ⟨4119, 4135, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_99 :
    pcp094_evBoxOk 4
      ⟨4135, 4151, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_100 :
    pcp094_evBoxOk 4
      ⟨4151, 4167, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_101 :
    pcp094_evBoxOk 4
      ⟨4167, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_102 :
    pcp094_evBoxOk 4
      ⟨4183, 4199, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_103 :
    pcp094_evBoxOk 4
      ⟨4199, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_104 :
    pcp094_evBoxOk 4
      ⟨4215, 4231, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_105 :
    pcp094_evBoxOk 4
      ⟨4231, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_106 :
    pcp094_evBoxOk 4
      ⟨4247, 4263, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_107 :
    pcp094_evBoxOk 4
      ⟨4263, 4279, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_108 :
    pcp094_evBoxOk 4
      ⟨4279, 4295, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_109 :
    pcp094_evBoxOk 4
      ⟨4295, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_110 :
    pcp094_evBoxOk 4
      ⟨4311, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_111 :
    pcp094_evBoxOk 4
      ⟨4327, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_112 :
    pcp094_evBoxOk 4
      ⟨4343, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_113 :
    pcp094_evBoxOk 4
      ⟨4359, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_114 :
    pcp094_evBoxOk 4
      ⟨4375, 4391, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_115 :
    pcp094_evBoxOk 4
      ⟨4391, 4407, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_116 :
    pcp094_evBoxOk 4
      ⟨4407, 4423, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_117 :
    pcp094_evBoxOk 4
      ⟨4423, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_118 :
    pcp094_evBoxOk 4
      ⟨4439, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_119 :
    pcp094_evBoxOk 4
      ⟨4455, 4471, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_120 :
    pcp094_evBoxOk 4
      ⟨4471, 4487, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_121 :
    pcp094_evBoxOk 4
      ⟨4487, 4503, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_122 :
    pcp094_evBoxOk 4
      ⟨4503, 4519, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_123 :
    pcp094_evBoxOk 4
      ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_124 :
    pcp094_evBoxOk 4
      ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_125 :
    pcp094_evBoxOk 4
      ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_126 :
    pcp094_evBoxOk 4
      ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_127 :
    pcp094_evBoxOk 4
      ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_128 :
    pcp094_evBoxOk 4
      ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_129 :
    pcp094_evBoxOk 4
      ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_130 :
    pcp094_evBoxOk 4
      ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_131 :
    pcp094_evBoxOk 4
      ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_132 :
    pcp094_evBoxOk 4
      ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_133 :
    pcp094_evBoxOk 4
      ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_134 :
    pcp094_evBoxOk 4
      ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_135 :
    pcp094_evBoxOk 4
      ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_136 :
    pcp094_evBoxOk 4
      ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_137 :
    pcp094_evBoxOk 4
      ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_138 :
    pcp094_evBoxOk 4
      ⟨4759, 4775, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_139 :
    pcp094_evBoxOk 4
      ⟨4775, 4791, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_140 :
    pcp094_evBoxOk 4
      ⟨4791, 4807, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_141 :
    pcp094_evBoxOk 4
      ⟨4807, 4823, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_142 :
    pcp094_evBoxOk 4
      ⟨4823, 4839, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_143 :
    pcp094_evBoxOk 4
      ⟨4839, 4855, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_144 :
    pcp094_evBoxOk 4
      ⟨4855, 4871, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_145 :
    pcp094_evBoxOk 4
      ⟨4871, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_146 :
    pcp094_evBoxOk 4
      ⟨4887, 4903, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_147 :
    pcp094_evBoxOk 4
      ⟨4903, 4919, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_148 :
    pcp094_evBoxOk 4
      ⟨4919, 4935, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_149 :
    pcp094_evBoxOk 4
      ⟨4935, 4951, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_150 :
    pcp094_evBoxOk 4
      ⟨4951, 4967, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_151 :
    pcp094_evBoxOk 4
      ⟨4967, 4983, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_152 :
    pcp094_evBoxOk 4
      ⟨4983, 4999, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_153 :
    pcp094_evBoxOk 4
      ⟨4999, 5015, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_154 :
    pcp094_evBoxOk 4
      ⟨5015, 5047, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_155 :
    pcp094_evBoxOk 4
      ⟨5047, 5079, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_156 :
    pcp094_evBoxOk 4
      ⟨5079, 5111, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_157 :
    pcp094_evBoxOk 4
      ⟨5111, 5143, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_158 :
    pcp094_evBoxOk 4
      ⟨5143, 5175, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_159 :
    pcp094_evBoxOk 4
      ⟨5175, 5207, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_160 :
    pcp094_evBoxOk 4
      ⟨5207, 5239, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_161 :
    pcp094_evBoxOk 4
      ⟨5239, 5271, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_162 :
    pcp094_evBoxOk 4
      ⟨5271, 5303, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_163 :
    pcp094_evBoxOk 4
      ⟨5303, 5335, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_164 :
    pcp094_evBoxOk 4
      ⟨5335, 5367, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_165 :
    pcp094_evBoxOk 4
      ⟨5367, 5399, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_166 :
    pcp094_evBoxOk 4
      ⟨5399, 5431, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_167 :
    pcp094_evBoxOk 4
      ⟨5431, 5463, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_168 :
    pcp094_evBoxOk 4
      ⟨5463, 5495, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_169 :
    pcp094_evBoxOk 4
      ⟨5495, 5527, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_170 :
    pcp094_evBoxOk 4
      ⟨5527, 5559, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_171 :
    pcp094_evBoxOk 4
      ⟨5559, 5591, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_172 :
    pcp094_evBoxOk 4
      ⟨5591, 5623, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_173 :
    pcp094_evBoxOk 4
      ⟨5623, 5655, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_174 :
    pcp094_evBoxOk 4
      ⟨5655, 5687, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_175 :
    pcp094_evBoxOk 4
      ⟨5687, 5719, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_176 :
    pcp094_evBoxOk 4
      ⟨5719, 5751, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_177 :
    pcp094_evBoxOk 4
      ⟨5751, 5815, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_178 :
    pcp094_evBoxOk 4
      ⟨5815, 5879, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_179 :
    pcp094_evBoxOk 4
      ⟨5879, 5943, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_180 :
    pcp094_evBoxOk 4
      ⟨5943, 6007, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_181 :
    pcp094_evBoxOk 4
      ⟨6007, 6071, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_182 :
    pcp094_evBoxOk 4
      ⟨6071, 6135, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_183 :
    pcp094_evBoxOk 4
      ⟨6135, 6199, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_184 :
    pcp094_evBoxOk 4
      ⟨6199, 6263, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_185 :
    pcp094_evBoxOk 4
      ⟨6263, 6327, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_186 :
    pcp094_evBoxOk 4
      ⟨6327, 6391, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_187 :
    pcp094_evBoxOk 4
      ⟨6391, 6455, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_188 :
    pcp094_evBoxOk 4
      ⟨6455, 6519, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_189 :
    pcp094_evBoxOk 4
      ⟨6519, 6583, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_190 :
    pcp094_evBoxOk 4
      ⟨6583, 6647, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_191 :
    pcp094_evBoxOk 4
      ⟨6647, 6711, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_192 :
    pcp094_evBoxOk 4
      ⟨6711, 6775, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_193 :
    pcp094_evBoxOk 4
      ⟨6775, 6839, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_194 :
    pcp094_evBoxOk 4
      ⟨6839, 6967, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_195 :
    pcp094_evBoxOk 4
      ⟨6967, 7095, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_196 :
    pcp094_evBoxOk 4
      ⟨7095, 7223, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_197 :
    pcp094_evBoxOk 4
      ⟨7223, 7351, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_198 :
    pcp094_evBoxOk 4
      ⟨7351, 7479, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_199 :
    pcp094_evBoxOk 4
      ⟨7479, 7607, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_200 :
    pcp094_evBoxOk 4
      ⟨7607, 7735, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_201 :
    pcp094_evBoxOk 4
      ⟨7735, 7863, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_202 :
    pcp094_evBoxOk 4
      ⟨7863, 7991, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_203 :
    pcp094_evBoxOk 4
      ⟨7991, 8119, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_204 :
    pcp094_evBoxOk 4
      ⟨8119, 8247, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_205 :
    pcp094_evBoxOk 4
      ⟨8247, 8375, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_206 :
    pcp094_evBoxOk 4
      ⟨8375, 8503, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_207 :
    pcp094_evBoxOk 4
      ⟨8503, 8631, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_208 :
    pcp094_evBoxOk 4
      ⟨8631, 8759, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_209 :
    pcp094_evBoxOk 4
      ⟨8759, 8887, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_210 :
    pcp094_evBoxOk 4
      ⟨8887, 9015, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_211 :
    pcp094_evBoxOk 4
      ⟨9015, 9143, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_212 :
    pcp094_evBoxOk 4
      ⟨9143, 9399, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_213 :
    pcp094_evBoxOk 4
      ⟨9399, 9655, 512, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_214 :
    pcp094_evBoxOk 4
      ⟨9655, 9911, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_215 :
    pcp094_evBoxOk 4
      ⟨9911, 10167, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_216 :
    pcp094_evBoxOk 4
      ⟨10167, 10423, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_217 :
    pcp094_evBoxOk 4
      ⟨10423, 10679, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_218 :
    pcp094_evBoxOk 4
      ⟨10679, 10935, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_219 :
    pcp094_evBoxOk 4
      ⟨10935, 11191, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_220 :
    pcp094_evBoxOk 4
      ⟨11191, 11447, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_221 :
    pcp094_evBoxOk 4
      ⟨11447, 11703, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_222 :
    pcp094_evBoxOk 4
      ⟨11703, 11959, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_223 :
    pcp094_evBoxOk 4
      ⟨11959, 12215, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_224 :
    pcp094_evBoxOk 4
      ⟨12215, 12471, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_225 :
    pcp094_evBoxOk 4
      ⟨12471, 12727, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_226 :
    pcp094_evBoxOk 4
      ⟨12727, 12983, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_227 :
    pcp094_evBoxOk 4
      ⟨12983, 13239, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_228 :
    pcp094_evBoxOk 4
      ⟨13239, 13495, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_229 :
    pcp094_evBoxOk 4
      ⟨13495, 13751, 512, 11, 2, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_230 :
    pcp094_evBoxOk 4
      ⟨13751, 14263, 512, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_231 :
    pcp094_evBoxOk 4
      ⟨14263, 14775, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_232 :
    pcp094_evBoxOk 4
      ⟨14775, 15287, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_233 :
    pcp094_evBoxOk 4
      ⟨15287, 15799, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_234 :
    pcp094_evBoxOk 4
      ⟨15799, 16311, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_235 :
    pcp094_evBoxOk 4
      ⟨16311, 16823, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_236 :
    pcp094_evBoxOk 4
      ⟨16823, 17335, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_237 :
    pcp094_evBoxOk 4
      ⟨17335, 17847, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_238 :
    pcp094_evBoxOk 4
      ⟨17847, 18359, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_239 :
    pcp094_evBoxOk 4
      ⟨18359, 18871, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_240 :
    pcp094_evBoxOk 4
      ⟨18871, 19383, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_241 :
    pcp094_evBoxOk 4
      ⟨19383, 19895, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_242 :
    pcp094_evBoxOk 4
      ⟨19895, 20407, 512, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_243 :
    pcp094_evBoxOk 4
      ⟨20407, 20919, 512, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_244 :
    pcp094_evBoxOk 4
      ⟨20919, 21431, 512, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_245 :
    pcp094_evBoxOk 4
      ⟨21431, 21943, 512, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_246 :
    pcp094_evBoxOk 4
      ⟨21943, 22455, 512, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_247 :
    pcp094_evBoxOk 4
      ⟨22455, 22967, 512, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_248 :
    pcp094_evBoxOk 4
      ⟨22967, 23479, 512, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_249 :
    pcp094_evBoxOk 4
      ⟨23479, 24503, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev4_s1_250 :
    pcp094_evBoxOk 4
      ⟨24503, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp094_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨2706, 2707, 512, 26, 9, 2⟩, ⟨2707, 2709, 512, 26, 8, 2⟩, ⟨2709, 2711, 512, 26, 7, 2⟩,
   ⟨2711, 2715, 512, 22, 8, 2⟩, ⟨2715, 2719, 512, 22, 7, 2⟩, ⟨2719, 2723, 512, 22, 7, 2⟩,
   ⟨2723, 2727, 512, 22, 7, 1⟩, ⟨2727, 2735, 512, 22, 8, 2⟩, ⟨2735, 2743, 512, 22, 7, 2⟩,
   ⟨2743, 2751, 512, 22, 7, 1⟩, ⟨2751, 2759, 512, 22, 7, 1⟩, ⟨2759, 2767, 512, 22, 6, 1⟩,
   ⟨2767, 2775, 512, 22, 6, 1⟩, ⟨2775, 2783, 512, 22, 6, 1⟩, ⟨2783, 2791, 512, 22, 6, 1⟩,
   ⟨2791, 2807, 512, 22, 7, 2⟩, ⟨2807, 2823, 512, 22, 7, 1⟩, ⟨2823, 2839, 512, 22, 6, 1⟩,
   ⟨2839, 2855, 512, 22, 6, 1⟩, ⟨2855, 2871, 512, 22, 6, 1⟩, ⟨2871, 2887, 512, 22, 6, 1⟩,
   ⟨2887, 2903, 512, 22, 6, 1⟩, ⟨2903, 2919, 512, 22, 6, 1⟩, ⟨2919, 2935, 512, 22, 5, 1⟩,
   ⟨2935, 2951, 512, 22, 5, 1⟩, ⟨2951, 2967, 512, 22, 5, 1⟩, ⟨2967, 2983, 512, 22, 5, 1⟩,
   ⟨2983, 2999, 512, 22, 5, 1⟩, ⟨2999, 3015, 512, 22, 5, 1⟩, ⟨3015, 3031, 512, 22, 5, 1⟩,
   ⟨3031, 3047, 512, 22, 5, 1⟩, ⟨3047, 3063, 512, 22, 5, 1⟩, ⟨3063, 3079, 512, 22, 5, 1⟩,
   ⟨3079, 3095, 512, 21, 5, 1⟩, ⟨3095, 3111, 512, 21, 5, 1⟩, ⟨3111, 3127, 512, 21, 5, 1⟩,
   ⟨3127, 3143, 512, 21, 5, 1⟩, ⟨3143, 3159, 512, 21, 5, 1⟩, ⟨3159, 3175, 512, 21, 5, 1⟩,
   ⟨3175, 3191, 512, 21, 5, 1⟩, ⟨3191, 3207, 512, 21, 5, 1⟩, ⟨3207, 3223, 512, 21, 5, 1⟩,
   ⟨3223, 3239, 512, 21, 5, 1⟩, ⟨3239, 3255, 512, 21, 5, 1⟩, ⟨3255, 3271, 512, 21, 5, 1⟩,
   ⟨3271, 3287, 512, 21, 5, 1⟩, ⟨3287, 3303, 512, 21, 5, 1⟩, ⟨3303, 3319, 512, 21, 5, 1⟩,
   ⟨3319, 3335, 512, 21, 5, 1⟩, ⟨3335, 3351, 512, 21, 5, 1⟩, ⟨3351, 3367, 512, 21, 5, 1⟩,
   ⟨3367, 3383, 512, 21, 5, 1⟩, ⟨3383, 3399, 512, 21, 5, 1⟩, ⟨3399, 3415, 512, 21, 5, 1⟩,
   ⟨3415, 3431, 512, 21, 5, 1⟩, ⟨3431, 3447, 512, 21, 5, 1⟩, ⟨3447, 3463, 512, 21, 5, 1⟩,
   ⟨3463, 3479, 512, 21, 5, 1⟩, ⟨3479, 3495, 512, 21, 5, 1⟩, ⟨3495, 3511, 512, 21, 6, 1⟩]
def pcp094_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨3511, 3527, 512, 21, 6, 1⟩, ⟨3527, 3543, 512, 21, 6, 1⟩, ⟨3543, 3559, 512, 21, 6, 1⟩,
   ⟨3559, 3575, 512, 21, 6, 1⟩, ⟨3575, 3591, 512, 21, 6, 1⟩, ⟨3591, 3607, 512, 21, 6, 1⟩,
   ⟨3607, 3623, 512, 21, 6, 1⟩, ⟨3623, 3639, 512, 21, 6, 1⟩, ⟨3639, 3655, 512, 21, 6, 1⟩,
   ⟨3655, 3671, 512, 21, 6, 1⟩, ⟨3671, 3687, 512, 21, 6, 1⟩, ⟨3687, 3703, 512, 21, 6, 1⟩,
   ⟨3703, 3719, 512, 21, 6, 1⟩, ⟨3719, 3735, 512, 21, 6, 1⟩, ⟨3735, 3751, 512, 21, 6, 1⟩,
   ⟨3751, 3767, 512, 21, 6, 1⟩, ⟨3767, 3783, 512, 21, 6, 1⟩, ⟨3783, 3799, 512, 21, 6, 1⟩,
   ⟨3799, 3815, 512, 21, 6, 1⟩, ⟨3815, 3831, 512, 21, 6, 1⟩, ⟨3831, 3847, 512, 21, 6, 1⟩,
   ⟨3847, 3863, 512, 21, 6, 1⟩, ⟨3863, 3879, 512, 21, 5, 1⟩, ⟨3879, 3895, 512, 21, 5, 1⟩,
   ⟨3895, 3911, 512, 21, 5, 1⟩, ⟨3911, 3927, 512, 21, 5, 1⟩, ⟨3927, 3943, 512, 21, 5, 1⟩,
   ⟨3943, 3959, 512, 21, 5, 1⟩, ⟨3959, 3975, 512, 21, 5, 1⟩, ⟨3975, 3991, 512, 21, 5, 1⟩,
   ⟨3991, 4007, 512, 21, 5, 1⟩, ⟨4007, 4023, 512, 21, 5, 1⟩, ⟨4023, 4039, 512, 21, 5, 1⟩,
   ⟨4039, 4055, 512, 21, 5, 1⟩, ⟨4055, 4071, 512, 21, 5, 1⟩, ⟨4071, 4087, 512, 21, 5, 1⟩,
   ⟨4087, 4103, 512, 21, 5, 1⟩, ⟨4103, 4119, 512, 20, 5, 1⟩, ⟨4119, 4135, 512, 20, 5, 1⟩,
   ⟨4135, 4151, 512, 20, 5, 1⟩, ⟨4151, 4167, 512, 20, 5, 1⟩, ⟨4167, 4183, 512, 20, 5, 1⟩,
   ⟨4183, 4199, 512, 20, 5, 1⟩, ⟨4199, 4215, 512, 20, 5, 1⟩, ⟨4215, 4231, 512, 20, 5, 1⟩,
   ⟨4231, 4247, 512, 20, 5, 1⟩, ⟨4247, 4263, 512, 20, 5, 1⟩, ⟨4263, 4279, 512, 20, 5, 1⟩,
   ⟨4279, 4295, 512, 20, 5, 1⟩, ⟨4295, 4311, 512, 20, 5, 1⟩, ⟨4311, 4327, 512, 20, 5, 1⟩,
   ⟨4327, 4343, 512, 20, 5, 1⟩, ⟨4343, 4359, 512, 20, 5, 1⟩, ⟨4359, 4375, 512, 20, 5, 1⟩,
   ⟨4375, 4391, 512, 20, 5, 1⟩, ⟨4391, 4407, 512, 20, 5, 1⟩, ⟨4407, 4423, 512, 20, 5, 1⟩,
   ⟨4423, 4439, 512, 20, 5, 1⟩, ⟨4439, 4455, 512, 20, 5, 1⟩, ⟨4455, 4471, 512, 20, 5, 1⟩]
def pcp094_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨4471, 4487, 512, 20, 5, 1⟩, ⟨4487, 4503, 512, 20, 5, 1⟩, ⟨4503, 4519, 512, 20, 5, 1⟩,
   ⟨4519, 4535, 512, 20, 5, 1⟩, ⟨4535, 4551, 512, 20, 5, 1⟩, ⟨4551, 4567, 512, 20, 5, 1⟩,
   ⟨4567, 4583, 512, 20, 5, 1⟩, ⟨4583, 4599, 512, 20, 5, 1⟩, ⟨4599, 4615, 512, 20, 5, 1⟩,
   ⟨4615, 4631, 512, 20, 5, 1⟩, ⟨4631, 4647, 512, 20, 5, 1⟩, ⟨4647, 4663, 512, 20, 5, 1⟩,
   ⟨4663, 4679, 512, 20, 5, 1⟩, ⟨4679, 4695, 512, 20, 5, 1⟩, ⟨4695, 4711, 512, 20, 5, 1⟩,
   ⟨4711, 4727, 512, 20, 5, 1⟩, ⟨4727, 4743, 512, 20, 5, 1⟩, ⟨4743, 4759, 512, 20, 5, 1⟩,
   ⟨4759, 4775, 512, 20, 5, 1⟩, ⟨4775, 4791, 512, 20, 5, 1⟩, ⟨4791, 4807, 512, 20, 5, 1⟩,
   ⟨4807, 4823, 512, 20, 5, 1⟩, ⟨4823, 4839, 512, 20, 5, 1⟩, ⟨4839, 4855, 512, 20, 5, 1⟩,
   ⟨4855, 4871, 512, 20, 5, 1⟩, ⟨4871, 4887, 512, 20, 5, 1⟩, ⟨4887, 4903, 512, 20, 5, 1⟩,
   ⟨4903, 4919, 512, 20, 5, 1⟩, ⟨4919, 4935, 512, 20, 5, 1⟩, ⟨4935, 4951, 512, 20, 5, 1⟩,
   ⟨4951, 4967, 512, 20, 5, 1⟩, ⟨4967, 4983, 512, 20, 5, 1⟩, ⟨4983, 4999, 512, 20, 5, 1⟩,
   ⟨4999, 5015, 512, 20, 5, 1⟩, ⟨5015, 5047, 512, 20, 6, 2⟩, ⟨5047, 5079, 512, 20, 6, 1⟩,
   ⟨5079, 5111, 512, 20, 6, 1⟩, ⟨5111, 5143, 512, 20, 5, 1⟩, ⟨5143, 5175, 512, 19, 5, 1⟩,
   ⟨5175, 5207, 512, 19, 5, 1⟩, ⟨5207, 5239, 512, 19, 5, 1⟩, ⟨5239, 5271, 512, 19, 5, 1⟩,
   ⟨5271, 5303, 512, 19, 5, 1⟩, ⟨5303, 5335, 512, 19, 5, 1⟩, ⟨5335, 5367, 512, 19, 5, 1⟩,
   ⟨5367, 5399, 512, 19, 5, 1⟩, ⟨5399, 5431, 512, 19, 4, 1⟩, ⟨5431, 5463, 512, 19, 4, 1⟩,
   ⟨5463, 5495, 512, 19, 4, 1⟩, ⟨5495, 5527, 512, 19, 4, 1⟩, ⟨5527, 5559, 512, 19, 4, 1⟩,
   ⟨5559, 5591, 512, 19, 4, 1⟩, ⟨5591, 5623, 512, 19, 4, 1⟩, ⟨5623, 5655, 512, 19, 4, 1⟩,
   ⟨5655, 5687, 512, 19, 4, 1⟩, ⟨5687, 5719, 512, 19, 4, 1⟩, ⟨5719, 5751, 512, 19, 4, 1⟩,
   ⟨5751, 5815, 512, 19, 5, 1⟩, ⟨5815, 5879, 512, 19, 5, 1⟩, ⟨5879, 5943, 512, 19, 4, 1⟩]
def pcp094_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨5943, 6007, 512, 19, 4, 1⟩, ⟨6007, 6071, 512, 19, 4, 1⟩, ⟨6071, 6135, 512, 19, 4, 1⟩,
   ⟨6135, 6199, 512, 19, 4, 1⟩, ⟨6199, 6263, 512, 18, 4, 1⟩, ⟨6263, 6327, 512, 18, 4, 1⟩,
   ⟨6327, 6391, 512, 18, 4, 1⟩, ⟨6391, 6455, 512, 18, 4, 1⟩, ⟨6455, 6519, 512, 18, 4, 1⟩,
   ⟨6519, 6583, 512, 18, 4, 1⟩, ⟨6583, 6647, 512, 18, 4, 1⟩, ⟨6647, 6711, 512, 18, 3, 1⟩,
   ⟨6711, 6775, 512, 18, 3, 1⟩, ⟨6775, 6839, 512, 18, 3, 1⟩, ⟨6839, 6967, 512, 18, 5, 1⟩,
   ⟨6967, 7095, 512, 18, 4, 1⟩, ⟨7095, 7223, 512, 18, 4, 1⟩, ⟨7223, 7351, 512, 17, 4, 1⟩,
   ⟨7351, 7479, 512, 17, 4, 1⟩, ⟨7479, 7607, 512, 17, 3, 1⟩, ⟨7607, 7735, 512, 17, 3, 1⟩,
   ⟨7735, 7863, 512, 17, 3, 1⟩, ⟨7863, 7991, 512, 17, 3, 1⟩, ⟨7991, 8119, 512, 17, 3, 1⟩,
   ⟨8119, 8247, 512, 17, 3, 1⟩, ⟨8247, 8375, 512, 16, 3, 1⟩, ⟨8375, 8503, 512, 16, 3, 1⟩,
   ⟨8503, 8631, 512, 16, 3, 1⟩, ⟨8631, 8759, 512, 16, 3, 1⟩, ⟨8759, 8887, 512, 16, 3, 1⟩,
   ⟨8887, 9015, 512, 16, 3, 1⟩, ⟨9015, 9143, 512, 16, 3, 1⟩, ⟨9143, 9399, 512, 16, 4, 1⟩,
   ⟨9399, 9655, 512, 15, 4, 1⟩, ⟨9655, 9911, 512, 15, 3, 1⟩, ⟨9911, 10167, 512, 15, 3, 1⟩,
   ⟨10167, 10423, 512, 15, 3, 1⟩, ⟨10423, 10679, 512, 14, 3, 1⟩, ⟨10679, 10935, 512, 14, 3, 1⟩,
   ⟨10935, 11191, 512, 14, 3, 1⟩, ⟨11191, 11447, 512, 14, 3, 1⟩, ⟨11447, 11703, 512, 13, 3, 1⟩,
   ⟨11703, 11959, 512, 13, 3, 1⟩, ⟨11959, 12215, 512, 13, 3, 1⟩, ⟨12215, 12471, 512, 13, 3, 1⟩,
   ⟨12471, 12727, 512, 12, 3, 1⟩, ⟨12727, 12983, 512, 12, 3, 1⟩, ⟨12983, 13239, 512, 12, 3, 1⟩,
   ⟨13239, 13495, 512, 12, 3, 1⟩, ⟨13495, 13751, 512, 11, 2, 1⟩, ⟨13751, 14263, 512, 11, 4, 1⟩,
   ⟨14263, 14775, 512, 11, 3, 1⟩, ⟨14775, 15287, 512, 10, 3, 1⟩, ⟨15287, 15799, 512, 10, 3, 1⟩,
   ⟨15799, 16311, 512, 9, 3, 1⟩, ⟨16311, 16823, 512, 9, 3, 1⟩, ⟨16823, 17335, 512, 8, 3, 1⟩,
   ⟨17335, 17847, 512, 8, 3, 1⟩, ⟨17847, 18359, 512, 7, 3, 1⟩, ⟨18359, 18871, 512, 7, 3, 1⟩]
def pcp094_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨18871, 19383, 512, 6, 3, 1⟩, ⟨19383, 19895, 512, 6, 3, 1⟩, ⟨19895, 20407, 512, 5, 2, 1⟩,
   ⟨20407, 20919, 512, 5, 2, 1⟩, ⟨20919, 21431, 512, 4, 4, 0⟩, ⟨21431, 21943, 512, 4, 3, 0⟩,
   ⟨21943, 22455, 512, 3, 3, 0⟩, ⟨22455, 22967, 512, 3, 3, 0⟩, ⟨22967, 23479, 512, 2, 2, 0⟩,
   ⟨23479, 24503, 512, 2, 2, 1⟩, ⟨24503, 24576, 512, 1, 1, 0⟩]
def pcp094_ev4_s1_boxes : List EvenFastBox :=
  pcp094_ev4_s1_boxes_c0 ++ pcp094_ev4_s1_boxes_c1 ++ pcp094_ev4_s1_boxes_c2 ++
  pcp094_ev4_s1_boxes_c3 ++ pcp094_ev4_s1_boxes_c4
private theorem pcp094_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      3511 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      2706 512 (pcp094_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_59 <|
  hr
private theorem pcp094_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      4471 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      3511 512 (pcp094_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_119 <|
  hr
private theorem pcp094_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      5943 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      4471 512 (pcp094_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_179 <|
  hr
private theorem pcp094_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      18871 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      5943 512 (pcp094_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_239 <|
  hr
private theorem pcp094_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      18871 512 pcp094_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev4_s1_250 <|
  checkEvenSegFast_nil (by decide)
theorem pcp094_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      4 48 1 24576 512
      2706 512 pcp094_ev4_s1_boxes = true :=
  pcp094_ev4_s1_ok_s0 <|
  pcp094_ev4_s1_ok_s1 <|
  pcp094_ev4_s1_ok_s2 <|
  pcp094_ev4_s1_ok_s3 <|
  pcp094_ev4_s1_ok_last

theorem pcp094_ev4_s1 :
    OnRect 1021 1024 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 4
        2706 512 24576 512) :=
  pcp094_evenSeg 4 2706 512 (by decide) 24576 512 (by decide)
    pcp094_ev4_s1_boxes rfl pcp094_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
