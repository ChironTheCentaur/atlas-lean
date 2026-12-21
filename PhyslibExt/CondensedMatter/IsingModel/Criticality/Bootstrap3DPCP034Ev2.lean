/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP034Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp034_ev4_s0_0 :
    pcp034_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_1 :
    pcp034_evBoxOk 4
      ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_2 :
    pcp034_evBoxOk 4
      ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_3 :
    pcp034_evBoxOk 4
      ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_4 :
    pcp034_evBoxOk 4
      ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_5 :
    pcp034_evBoxOk 4
      ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_6 :
    pcp034_evBoxOk 4
      ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_7 :
    pcp034_evBoxOk 4
      ⟨653, 655, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_8 :
    pcp034_evBoxOk 4
      ⟨655, 657, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_9 :
    pcp034_evBoxOk 4
      ⟨657, 659, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_10 :
    pcp034_evBoxOk 4
      ⟨659, 660, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_11 :
    pcp034_evBoxOk 4
      ⟨660, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_12 :
    pcp034_evBoxOk 4
      ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_13 :
    pcp034_evBoxOk 4
      ⟨662, 663, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_14 :
    pcp034_evBoxOk 4
      ⟨663, 664, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_15 :
    pcp034_evBoxOk 4
      ⟨664, 665, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_16 :
    pcp034_evBoxOk 4
      ⟨665, 666, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_17 :
    pcp034_evBoxOk 4
      ⟨1332, 1333, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_18 :
    pcp034_evBoxOk 4
      ⟨1333, 1334, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_19 :
    pcp034_evBoxOk 4
      ⟨1334, 1335, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_20 :
    pcp034_evBoxOk 4
      ⟨2670, 2671, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_21 :
    pcp034_evBoxOk 4
      ⟨2671, 2672, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_22 :
    pcp034_evBoxOk 4
      ⟨2672, 2673, 512, 26, 9, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_23 :
    pcp034_evBoxOk 4
      ⟨5346, 5347, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s0_24 :
    pcp034_evBoxOk 4
      ⟨5347, 5348, 1024, 26, 10, 2⟩ = true := by
  decide +kernel
def pcp034_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 2⟩, ⟨641, 643, 128, 22, 6, 1⟩, ⟨643, 645, 128, 22, 6, 1⟩,
   ⟨645, 647, 128, 22, 6, 1⟩, ⟨647, 649, 128, 22, 6, 1⟩, ⟨649, 651, 128, 22, 6, 1⟩,
   ⟨651, 653, 128, 22, 6, 1⟩, ⟨653, 655, 128, 22, 7, 1⟩, ⟨655, 657, 128, 22, 7, 1⟩,
   ⟨657, 659, 128, 22, 7, 2⟩, ⟨659, 660, 128, 22, 7, 1⟩, ⟨660, 661, 128, 22, 7, 1⟩,
   ⟨661, 662, 128, 22, 7, 1⟩, ⟨662, 663, 128, 22, 7, 2⟩, ⟨663, 664, 128, 22, 7, 2⟩,
   ⟨664, 665, 128, 22, 8, 2⟩, ⟨665, 666, 128, 22, 8, 2⟩, ⟨1332, 1333, 256, 26, 7, 2⟩,
   ⟨1333, 1334, 256, 26, 8, 2⟩, ⟨1334, 1335, 256, 26, 8, 2⟩, ⟨2670, 2671, 512, 26, 8, 2⟩,
   ⟨2671, 2672, 512, 26, 8, 2⟩, ⟨2672, 2673, 512, 26, 9, 2⟩, ⟨5346, 5347, 1024, 26, 9, 2⟩,
   ⟨5347, 5348, 1024, 26, 10, 2⟩]
theorem pcp034_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 5348 1024 640 128 pcp034_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp034_ev4_s0 :
    OnRect 515 517 1320 1330 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 4
        640 128 5348 1024) :=
  pcp034_evenSeg 4 640 128 (by decide) 5348 1024 (by decide)
    pcp034_ev4_s0_boxes rfl pcp034_ev4_s0_ok

theorem pcp034_ev4_s1_0 :
    pcp034_evBoxOk 4
      ⟨2682, 2683, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_1 :
    pcp034_evBoxOk 4
      ⟨2683, 2685, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_2 :
    pcp034_evBoxOk 4
      ⟨2685, 2687, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_3 :
    pcp034_evBoxOk 4
      ⟨2687, 2689, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_4 :
    pcp034_evBoxOk 4
      ⟨2689, 2691, 512, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_5 :
    pcp034_evBoxOk 4
      ⟨2691, 2695, 512, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_6 :
    pcp034_evBoxOk 4
      ⟨2695, 2699, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_7 :
    pcp034_evBoxOk 4
      ⟨2699, 2703, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_8 :
    pcp034_evBoxOk 4
      ⟨2703, 2707, 512, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_9 :
    pcp034_evBoxOk 4
      ⟨2707, 2711, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_10 :
    pcp034_evBoxOk 4
      ⟨2711, 2715, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_11 :
    pcp034_evBoxOk 4
      ⟨2715, 2723, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_12 :
    pcp034_evBoxOk 4
      ⟨2723, 2731, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_13 :
    pcp034_evBoxOk 4
      ⟨2731, 2739, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_14 :
    pcp034_evBoxOk 4
      ⟨2739, 2747, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_15 :
    pcp034_evBoxOk 4
      ⟨2747, 2755, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_16 :
    pcp034_evBoxOk 4
      ⟨2755, 2763, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_17 :
    pcp034_evBoxOk 4
      ⟨2763, 2771, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_18 :
    pcp034_evBoxOk 4
      ⟨2771, 2779, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_19 :
    pcp034_evBoxOk 4
      ⟨2779, 2787, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_20 :
    pcp034_evBoxOk 4
      ⟨2787, 2795, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_21 :
    pcp034_evBoxOk 4
      ⟨2795, 2811, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_22 :
    pcp034_evBoxOk 4
      ⟨2811, 2827, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_23 :
    pcp034_evBoxOk 4
      ⟨2827, 2843, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_24 :
    pcp034_evBoxOk 4
      ⟨2843, 2859, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_25 :
    pcp034_evBoxOk 4
      ⟨2859, 2875, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_26 :
    pcp034_evBoxOk 4
      ⟨2875, 2891, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_27 :
    pcp034_evBoxOk 4
      ⟨2891, 2907, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_28 :
    pcp034_evBoxOk 4
      ⟨2907, 2923, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_29 :
    pcp034_evBoxOk 4
      ⟨2923, 2939, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_30 :
    pcp034_evBoxOk 4
      ⟨2939, 2955, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_31 :
    pcp034_evBoxOk 4
      ⟨2955, 2971, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_32 :
    pcp034_evBoxOk 4
      ⟨2971, 2987, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_33 :
    pcp034_evBoxOk 4
      ⟨2987, 3003, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_34 :
    pcp034_evBoxOk 4
      ⟨3003, 3019, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_35 :
    pcp034_evBoxOk 4
      ⟨3019, 3035, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_36 :
    pcp034_evBoxOk 4
      ⟨3035, 3051, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_37 :
    pcp034_evBoxOk 4
      ⟨3051, 3067, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_38 :
    pcp034_evBoxOk 4
      ⟨3067, 3083, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_39 :
    pcp034_evBoxOk 4
      ⟨3083, 3099, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_40 :
    pcp034_evBoxOk 4
      ⟨3099, 3115, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_41 :
    pcp034_evBoxOk 4
      ⟨3115, 3131, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_42 :
    pcp034_evBoxOk 4
      ⟨3131, 3147, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_43 :
    pcp034_evBoxOk 4
      ⟨3147, 3163, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_44 :
    pcp034_evBoxOk 4
      ⟨3163, 3179, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_45 :
    pcp034_evBoxOk 4
      ⟨3179, 3187, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_46 :
    pcp034_evBoxOk 4
      ⟨3187, 3195, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_47 :
    pcp034_evBoxOk 4
      ⟨3195, 3203, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_48 :
    pcp034_evBoxOk 4
      ⟨3203, 3211, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_49 :
    pcp034_evBoxOk 4
      ⟨3211, 3219, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_50 :
    pcp034_evBoxOk 4
      ⟨3219, 3227, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_51 :
    pcp034_evBoxOk 4
      ⟨3227, 3235, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_52 :
    pcp034_evBoxOk 4
      ⟨3235, 3243, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_53 :
    pcp034_evBoxOk 4
      ⟨3243, 3251, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_54 :
    pcp034_evBoxOk 4
      ⟨3251, 3259, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_55 :
    pcp034_evBoxOk 4
      ⟨3259, 3267, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_56 :
    pcp034_evBoxOk 4
      ⟨3267, 3275, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_57 :
    pcp034_evBoxOk 4
      ⟨3275, 3283, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_58 :
    pcp034_evBoxOk 4
      ⟨3283, 3291, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_59 :
    pcp034_evBoxOk 4
      ⟨3291, 3299, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_60 :
    pcp034_evBoxOk 4
      ⟨3299, 3307, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_61 :
    pcp034_evBoxOk 4
      ⟨3307, 3315, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_62 :
    pcp034_evBoxOk 4
      ⟨3315, 3323, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_63 :
    pcp034_evBoxOk 4
      ⟨3323, 3331, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_64 :
    pcp034_evBoxOk 4
      ⟨3331, 3339, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_65 :
    pcp034_evBoxOk 4
      ⟨3339, 3347, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_66 :
    pcp034_evBoxOk 4
      ⟨3347, 3355, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_67 :
    pcp034_evBoxOk 4
      ⟨3355, 3363, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_68 :
    pcp034_evBoxOk 4
      ⟨3363, 3371, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_69 :
    pcp034_evBoxOk 4
      ⟨3371, 3379, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_70 :
    pcp034_evBoxOk 4
      ⟨3379, 3387, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_71 :
    pcp034_evBoxOk 4
      ⟨3387, 3395, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_72 :
    pcp034_evBoxOk 4
      ⟨3395, 3403, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_73 :
    pcp034_evBoxOk 4
      ⟨3403, 3411, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_74 :
    pcp034_evBoxOk 4
      ⟨3411, 3419, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_75 :
    pcp034_evBoxOk 4
      ⟨3419, 3427, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_76 :
    pcp034_evBoxOk 4
      ⟨3427, 3435, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_77 :
    pcp034_evBoxOk 4
      ⟨3435, 3443, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_78 :
    pcp034_evBoxOk 4
      ⟨3443, 3451, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_79 :
    pcp034_evBoxOk 4
      ⟨3451, 3459, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_80 :
    pcp034_evBoxOk 4
      ⟨3459, 3467, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_81 :
    pcp034_evBoxOk 4
      ⟨3467, 3475, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_82 :
    pcp034_evBoxOk 4
      ⟨3475, 3483, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_83 :
    pcp034_evBoxOk 4
      ⟨3483, 3491, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_84 :
    pcp034_evBoxOk 4
      ⟨3491, 3499, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_85 :
    pcp034_evBoxOk 4
      ⟨3499, 3507, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_86 :
    pcp034_evBoxOk 4
      ⟨3507, 3515, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_87 :
    pcp034_evBoxOk 4
      ⟨3515, 3523, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_88 :
    pcp034_evBoxOk 4
      ⟨3523, 3531, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_89 :
    pcp034_evBoxOk 4
      ⟨3531, 3539, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_90 :
    pcp034_evBoxOk 4
      ⟨3539, 3547, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_91 :
    pcp034_evBoxOk 4
      ⟨3547, 3555, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_92 :
    pcp034_evBoxOk 4
      ⟨3555, 3563, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_93 :
    pcp034_evBoxOk 4
      ⟨3563, 3571, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_94 :
    pcp034_evBoxOk 4
      ⟨3571, 3579, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_95 :
    pcp034_evBoxOk 4
      ⟨3579, 3587, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_96 :
    pcp034_evBoxOk 4
      ⟨3587, 3595, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_97 :
    pcp034_evBoxOk 4
      ⟨3595, 3603, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_98 :
    pcp034_evBoxOk 4
      ⟨3603, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_99 :
    pcp034_evBoxOk 4
      ⟨3611, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_100 :
    pcp034_evBoxOk 4
      ⟨3619, 3627, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_101 :
    pcp034_evBoxOk 4
      ⟨3627, 3635, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_102 :
    pcp034_evBoxOk 4
      ⟨3635, 3643, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_103 :
    pcp034_evBoxOk 4
      ⟨3643, 3651, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_104 :
    pcp034_evBoxOk 4
      ⟨3651, 3659, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_105 :
    pcp034_evBoxOk 4
      ⟨3659, 3667, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_106 :
    pcp034_evBoxOk 4
      ⟨3667, 3675, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_107 :
    pcp034_evBoxOk 4
      ⟨3675, 3683, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_108 :
    pcp034_evBoxOk 4
      ⟨3683, 3691, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_109 :
    pcp034_evBoxOk 4
      ⟨3691, 3699, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_110 :
    pcp034_evBoxOk 4
      ⟨3699, 3707, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_111 :
    pcp034_evBoxOk 4
      ⟨3707, 3715, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_112 :
    pcp034_evBoxOk 4
      ⟨3715, 3723, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_113 :
    pcp034_evBoxOk 4
      ⟨3723, 3731, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_114 :
    pcp034_evBoxOk 4
      ⟨3731, 3739, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_115 :
    pcp034_evBoxOk 4
      ⟨3739, 3747, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_116 :
    pcp034_evBoxOk 4
      ⟨3747, 3755, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_117 :
    pcp034_evBoxOk 4
      ⟨3755, 3763, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_118 :
    pcp034_evBoxOk 4
      ⟨3763, 3771, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_119 :
    pcp034_evBoxOk 4
      ⟨3771, 3779, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_120 :
    pcp034_evBoxOk 4
      ⟨3779, 3787, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_121 :
    pcp034_evBoxOk 4
      ⟨3787, 3795, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_122 :
    pcp034_evBoxOk 4
      ⟨3795, 3803, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_123 :
    pcp034_evBoxOk 4
      ⟨3803, 3811, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_124 :
    pcp034_evBoxOk 4
      ⟨3811, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_125 :
    pcp034_evBoxOk 4
      ⟨3819, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_126 :
    pcp034_evBoxOk 4
      ⟨3827, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_127 :
    pcp034_evBoxOk 4
      ⟨3835, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_128 :
    pcp034_evBoxOk 4
      ⟨3843, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_129 :
    pcp034_evBoxOk 4
      ⟨3851, 3859, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_130 :
    pcp034_evBoxOk 4
      ⟨3859, 3867, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_131 :
    pcp034_evBoxOk 4
      ⟨3867, 3875, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_132 :
    pcp034_evBoxOk 4
      ⟨3875, 3883, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_133 :
    pcp034_evBoxOk 4
      ⟨3883, 3891, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_134 :
    pcp034_evBoxOk 4
      ⟨3891, 3899, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_135 :
    pcp034_evBoxOk 4
      ⟨3899, 3907, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_136 :
    pcp034_evBoxOk 4
      ⟨3907, 3915, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_137 :
    pcp034_evBoxOk 4
      ⟨3915, 3923, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_138 :
    pcp034_evBoxOk 4
      ⟨3923, 3931, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_139 :
    pcp034_evBoxOk 4
      ⟨3931, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_140 :
    pcp034_evBoxOk 4
      ⟨3939, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_141 :
    pcp034_evBoxOk 4
      ⟨3947, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_142 :
    pcp034_evBoxOk 4
      ⟨3955, 3963, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_143 :
    pcp034_evBoxOk 4
      ⟨3963, 3971, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_144 :
    pcp034_evBoxOk 4
      ⟨3971, 3979, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_145 :
    pcp034_evBoxOk 4
      ⟨3979, 3987, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_146 :
    pcp034_evBoxOk 4
      ⟨3987, 3995, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_147 :
    pcp034_evBoxOk 4
      ⟨3995, 4003, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_148 :
    pcp034_evBoxOk 4
      ⟨4003, 4011, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_149 :
    pcp034_evBoxOk 4
      ⟨4011, 4019, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_150 :
    pcp034_evBoxOk 4
      ⟨4019, 4027, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_151 :
    pcp034_evBoxOk 4
      ⟨4027, 4035, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_152 :
    pcp034_evBoxOk 4
      ⟨4035, 4043, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_153 :
    pcp034_evBoxOk 4
      ⟨4043, 4051, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_154 :
    pcp034_evBoxOk 4
      ⟨4051, 4059, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_155 :
    pcp034_evBoxOk 4
      ⟨4059, 4067, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_156 :
    pcp034_evBoxOk 4
      ⟨4067, 4075, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_157 :
    pcp034_evBoxOk 4
      ⟨4075, 4083, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_158 :
    pcp034_evBoxOk 4
      ⟨4083, 4091, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_159 :
    pcp034_evBoxOk 4
      ⟨4091, 4099, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_160 :
    pcp034_evBoxOk 4
      ⟨4099, 4107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_161 :
    pcp034_evBoxOk 4
      ⟨4107, 4115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_162 :
    pcp034_evBoxOk 4
      ⟨4115, 4123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_163 :
    pcp034_evBoxOk 4
      ⟨4123, 4131, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_164 :
    pcp034_evBoxOk 4
      ⟨4131, 4139, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_165 :
    pcp034_evBoxOk 4
      ⟨4139, 4147, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_166 :
    pcp034_evBoxOk 4
      ⟨4147, 4155, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_167 :
    pcp034_evBoxOk 4
      ⟨4155, 4163, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_168 :
    pcp034_evBoxOk 4
      ⟨4163, 4171, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_169 :
    pcp034_evBoxOk 4
      ⟨4171, 4179, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_170 :
    pcp034_evBoxOk 4
      ⟨4179, 4187, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_171 :
    pcp034_evBoxOk 4
      ⟨4187, 4195, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_172 :
    pcp034_evBoxOk 4
      ⟨4195, 4203, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_173 :
    pcp034_evBoxOk 4
      ⟨4203, 4211, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_174 :
    pcp034_evBoxOk 4
      ⟨4211, 4219, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_175 :
    pcp034_evBoxOk 4
      ⟨4219, 4227, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_176 :
    pcp034_evBoxOk 4
      ⟨4227, 4235, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_177 :
    pcp034_evBoxOk 4
      ⟨4235, 4243, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_178 :
    pcp034_evBoxOk 4
      ⟨4243, 4251, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_179 :
    pcp034_evBoxOk 4
      ⟨4251, 4259, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_180 :
    pcp034_evBoxOk 4
      ⟨4259, 4267, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_181 :
    pcp034_evBoxOk 4
      ⟨4267, 4275, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_182 :
    pcp034_evBoxOk 4
      ⟨4275, 4283, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_183 :
    pcp034_evBoxOk 4
      ⟨4283, 4291, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_184 :
    pcp034_evBoxOk 4
      ⟨4291, 4299, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_185 :
    pcp034_evBoxOk 4
      ⟨4299, 4307, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_186 :
    pcp034_evBoxOk 4
      ⟨4307, 4315, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_187 :
    pcp034_evBoxOk 4
      ⟨4315, 4323, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_188 :
    pcp034_evBoxOk 4
      ⟨4323, 4331, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_189 :
    pcp034_evBoxOk 4
      ⟨4331, 4339, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_190 :
    pcp034_evBoxOk 4
      ⟨4339, 4347, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_191 :
    pcp034_evBoxOk 4
      ⟨4347, 4355, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_192 :
    pcp034_evBoxOk 4
      ⟨4355, 4363, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_193 :
    pcp034_evBoxOk 4
      ⟨4363, 4371, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_194 :
    pcp034_evBoxOk 4
      ⟨4371, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_195 :
    pcp034_evBoxOk 4
      ⟨4379, 4387, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_196 :
    pcp034_evBoxOk 4
      ⟨4387, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_197 :
    pcp034_evBoxOk 4
      ⟨4395, 4403, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_198 :
    pcp034_evBoxOk 4
      ⟨4403, 4411, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_199 :
    pcp034_evBoxOk 4
      ⟨4411, 4419, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_200 :
    pcp034_evBoxOk 4
      ⟨4419, 4427, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_201 :
    pcp034_evBoxOk 4
      ⟨4427, 4435, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_202 :
    pcp034_evBoxOk 4
      ⟨4435, 4443, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_203 :
    pcp034_evBoxOk 4
      ⟨4443, 4451, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_204 :
    pcp034_evBoxOk 4
      ⟨4451, 4459, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_205 :
    pcp034_evBoxOk 4
      ⟨4459, 4467, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_206 :
    pcp034_evBoxOk 4
      ⟨4467, 4475, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_207 :
    pcp034_evBoxOk 4
      ⟨4475, 4483, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_208 :
    pcp034_evBoxOk 4
      ⟨4483, 4491, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_209 :
    pcp034_evBoxOk 4
      ⟨4491, 4499, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_210 :
    pcp034_evBoxOk 4
      ⟨4499, 4507, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_211 :
    pcp034_evBoxOk 4
      ⟨4507, 4515, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_212 :
    pcp034_evBoxOk 4
      ⟨4515, 4523, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_213 :
    pcp034_evBoxOk 4
      ⟨4523, 4531, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_214 :
    pcp034_evBoxOk 4
      ⟨4531, 4539, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_215 :
    pcp034_evBoxOk 4
      ⟨4539, 4555, 512, 20, 8, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_216 :
    pcp034_evBoxOk 4
      ⟨4555, 4571, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_217 :
    pcp034_evBoxOk 4
      ⟨4571, 4587, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_218 :
    pcp034_evBoxOk 4
      ⟨4587, 4603, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_219 :
    pcp034_evBoxOk 4
      ⟨4603, 4619, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_220 :
    pcp034_evBoxOk 4
      ⟨4619, 4635, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_221 :
    pcp034_evBoxOk 4
      ⟨4635, 4651, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_222 :
    pcp034_evBoxOk 4
      ⟨4651, 4667, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_223 :
    pcp034_evBoxOk 4
      ⟨4667, 4683, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_224 :
    pcp034_evBoxOk 4
      ⟨4683, 4699, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_225 :
    pcp034_evBoxOk 4
      ⟨4699, 4715, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_226 :
    pcp034_evBoxOk 4
      ⟨4715, 4731, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_227 :
    pcp034_evBoxOk 4
      ⟨4731, 4747, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_228 :
    pcp034_evBoxOk 4
      ⟨4747, 4763, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_229 :
    pcp034_evBoxOk 4
      ⟨4763, 4779, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_230 :
    pcp034_evBoxOk 4
      ⟨4779, 4795, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_231 :
    pcp034_evBoxOk 4
      ⟨4795, 4811, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_232 :
    pcp034_evBoxOk 4
      ⟨4811, 4827, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_233 :
    pcp034_evBoxOk 4
      ⟨4827, 4843, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_234 :
    pcp034_evBoxOk 4
      ⟨4843, 4859, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_235 :
    pcp034_evBoxOk 4
      ⟨4859, 4875, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_236 :
    pcp034_evBoxOk 4
      ⟨4875, 4891, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_237 :
    pcp034_evBoxOk 4
      ⟨4891, 4907, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_238 :
    pcp034_evBoxOk 4
      ⟨4907, 4923, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_239 :
    pcp034_evBoxOk 4
      ⟨4923, 4939, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_240 :
    pcp034_evBoxOk 4
      ⟨4939, 4955, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_241 :
    pcp034_evBoxOk 4
      ⟨4955, 4971, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_242 :
    pcp034_evBoxOk 4
      ⟨4971, 4987, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_243 :
    pcp034_evBoxOk 4
      ⟨4987, 5003, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_244 :
    pcp034_evBoxOk 4
      ⟨5003, 5019, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_245 :
    pcp034_evBoxOk 4
      ⟨5019, 5035, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_246 :
    pcp034_evBoxOk 4
      ⟨5035, 5051, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_247 :
    pcp034_evBoxOk 4
      ⟨5051, 5067, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_248 :
    pcp034_evBoxOk 4
      ⟨5067, 5083, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_249 :
    pcp034_evBoxOk 4
      ⟨5083, 5099, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_250 :
    pcp034_evBoxOk 4
      ⟨5099, 5115, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_251 :
    pcp034_evBoxOk 4
      ⟨5115, 5131, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_252 :
    pcp034_evBoxOk 4
      ⟨5131, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_253 :
    pcp034_evBoxOk 4
      ⟨5147, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_254 :
    pcp034_evBoxOk 4
      ⟨5163, 5179, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_255 :
    pcp034_evBoxOk 4
      ⟨5179, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_256 :
    pcp034_evBoxOk 4
      ⟨5195, 5211, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_257 :
    pcp034_evBoxOk 4
      ⟨5211, 5227, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_258 :
    pcp034_evBoxOk 4
      ⟨5227, 5243, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_259 :
    pcp034_evBoxOk 4
      ⟨5243, 5259, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_260 :
    pcp034_evBoxOk 4
      ⟨5259, 5275, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_261 :
    pcp034_evBoxOk 4
      ⟨5275, 5291, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_262 :
    pcp034_evBoxOk 4
      ⟨5291, 5307, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_263 :
    pcp034_evBoxOk 4
      ⟨5307, 5323, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_264 :
    pcp034_evBoxOk 4
      ⟨5323, 5339, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_265 :
    pcp034_evBoxOk 4
      ⟨5339, 5355, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_266 :
    pcp034_evBoxOk 4
      ⟨5355, 5371, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_267 :
    pcp034_evBoxOk 4
      ⟨5371, 5387, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_268 :
    pcp034_evBoxOk 4
      ⟨5387, 5403, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_269 :
    pcp034_evBoxOk 4
      ⟨5403, 5419, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_270 :
    pcp034_evBoxOk 4
      ⟨5419, 5435, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_271 :
    pcp034_evBoxOk 4
      ⟨5435, 5451, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_272 :
    pcp034_evBoxOk 4
      ⟨5451, 5483, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_273 :
    pcp034_evBoxOk 4
      ⟨5483, 5515, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_274 :
    pcp034_evBoxOk 4
      ⟨5515, 5547, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_275 :
    pcp034_evBoxOk 4
      ⟨5547, 5579, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_276 :
    pcp034_evBoxOk 4
      ⟨5579, 5611, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_277 :
    pcp034_evBoxOk 4
      ⟨5611, 5643, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_278 :
    pcp034_evBoxOk 4
      ⟨5643, 5675, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_279 :
    pcp034_evBoxOk 4
      ⟨5675, 5707, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_280 :
    pcp034_evBoxOk 4
      ⟨5707, 5739, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_281 :
    pcp034_evBoxOk 4
      ⟨5739, 5771, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_282 :
    pcp034_evBoxOk 4
      ⟨5771, 5803, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_283 :
    pcp034_evBoxOk 4
      ⟨5803, 5835, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_284 :
    pcp034_evBoxOk 4
      ⟨5835, 5867, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_285 :
    pcp034_evBoxOk 4
      ⟨5867, 5899, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_286 :
    pcp034_evBoxOk 4
      ⟨5899, 5931, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_287 :
    pcp034_evBoxOk 4
      ⟨5931, 5963, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_288 :
    pcp034_evBoxOk 4
      ⟨5963, 5995, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_289 :
    pcp034_evBoxOk 4
      ⟨5995, 6027, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_290 :
    pcp034_evBoxOk 4
      ⟨6027, 6059, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_291 :
    pcp034_evBoxOk 4
      ⟨6059, 6091, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_292 :
    pcp034_evBoxOk 4
      ⟨6091, 6123, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_293 :
    pcp034_evBoxOk 4
      ⟨6123, 6155, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_294 :
    pcp034_evBoxOk 4
      ⟨6155, 6187, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_295 :
    pcp034_evBoxOk 4
      ⟨6187, 6219, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_296 :
    pcp034_evBoxOk 4
      ⟨6219, 6251, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_297 :
    pcp034_evBoxOk 4
      ⟨6251, 6315, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_298 :
    pcp034_evBoxOk 4
      ⟨6315, 6379, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_299 :
    pcp034_evBoxOk 4
      ⟨6379, 6443, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_300 :
    pcp034_evBoxOk 4
      ⟨6443, 6507, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_301 :
    pcp034_evBoxOk 4
      ⟨6507, 6571, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_302 :
    pcp034_evBoxOk 4
      ⟨6571, 6635, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_303 :
    pcp034_evBoxOk 4
      ⟨6635, 6699, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_304 :
    pcp034_evBoxOk 4
      ⟨6699, 6763, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_305 :
    pcp034_evBoxOk 4
      ⟨6763, 6827, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_306 :
    pcp034_evBoxOk 4
      ⟨6827, 6891, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_307 :
    pcp034_evBoxOk 4
      ⟨6891, 6955, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_308 :
    pcp034_evBoxOk 4
      ⟨6955, 7019, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_309 :
    pcp034_evBoxOk 4
      ⟨7019, 7083, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_310 :
    pcp034_evBoxOk 4
      ⟨7083, 7147, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_311 :
    pcp034_evBoxOk 4
      ⟨7147, 7211, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_312 :
    pcp034_evBoxOk 4
      ⟨7211, 7275, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_313 :
    pcp034_evBoxOk 4
      ⟨7275, 7339, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_314 :
    pcp034_evBoxOk 4
      ⟨7339, 7403, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_315 :
    pcp034_evBoxOk 4
      ⟨7403, 7467, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_316 :
    pcp034_evBoxOk 4
      ⟨7467, 7531, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_317 :
    pcp034_evBoxOk 4
      ⟨7531, 7595, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_318 :
    pcp034_evBoxOk 4
      ⟨7595, 7659, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_319 :
    pcp034_evBoxOk 4
      ⟨7659, 7787, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_320 :
    pcp034_evBoxOk 4
      ⟨7787, 7915, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_321 :
    pcp034_evBoxOk 4
      ⟨7915, 8043, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_322 :
    pcp034_evBoxOk 4
      ⟨8043, 8171, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_323 :
    pcp034_evBoxOk 4
      ⟨8171, 8299, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_324 :
    pcp034_evBoxOk 4
      ⟨8299, 8427, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_325 :
    pcp034_evBoxOk 4
      ⟨8427, 8555, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_326 :
    pcp034_evBoxOk 4
      ⟨8555, 8683, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_327 :
    pcp034_evBoxOk 4
      ⟨8683, 8811, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_328 :
    pcp034_evBoxOk 4
      ⟨8811, 8939, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_329 :
    pcp034_evBoxOk 4
      ⟨8939, 9067, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_330 :
    pcp034_evBoxOk 4
      ⟨9067, 9195, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_331 :
    pcp034_evBoxOk 4
      ⟨9195, 9323, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_332 :
    pcp034_evBoxOk 4
      ⟨9323, 9451, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_333 :
    pcp034_evBoxOk 4
      ⟨9451, 9579, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_334 :
    pcp034_evBoxOk 4
      ⟨9579, 9707, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_335 :
    pcp034_evBoxOk 4
      ⟨9707, 9835, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_336 :
    pcp034_evBoxOk 4
      ⟨9835, 9963, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_337 :
    pcp034_evBoxOk 4
      ⟨9963, 10091, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_338 :
    pcp034_evBoxOk 4
      ⟨10091, 10219, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_339 :
    pcp034_evBoxOk 4
      ⟨10219, 10347, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_340 :
    pcp034_evBoxOk 4
      ⟨10347, 10603, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_341 :
    pcp034_evBoxOk 4
      ⟨10603, 10859, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_342 :
    pcp034_evBoxOk 4
      ⟨10859, 11115, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_343 :
    pcp034_evBoxOk 4
      ⟨11115, 11371, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_344 :
    pcp034_evBoxOk 4
      ⟨11371, 11627, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_345 :
    pcp034_evBoxOk 4
      ⟨11627, 11883, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_346 :
    pcp034_evBoxOk 4
      ⟨11883, 12139, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_347 :
    pcp034_evBoxOk 4
      ⟨12139, 12395, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_348 :
    pcp034_evBoxOk 4
      ⟨12395, 12651, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_349 :
    pcp034_evBoxOk 4
      ⟨12651, 12907, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_350 :
    pcp034_evBoxOk 4
      ⟨12907, 13163, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_351 :
    pcp034_evBoxOk 4
      ⟨13163, 13419, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_352 :
    pcp034_evBoxOk 4
      ⟨13419, 13675, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_353 :
    pcp034_evBoxOk 4
      ⟨13675, 13931, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_354 :
    pcp034_evBoxOk 4
      ⟨13931, 14187, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_355 :
    pcp034_evBoxOk 4
      ⟨14187, 14443, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_356 :
    pcp034_evBoxOk 4
      ⟨14443, 14699, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_357 :
    pcp034_evBoxOk 4
      ⟨14699, 14955, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_358 :
    pcp034_evBoxOk 4
      ⟨14955, 15211, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_359 :
    pcp034_evBoxOk 4
      ⟨15211, 15467, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_360 :
    pcp034_evBoxOk 4
      ⟨15467, 15723, 512, 9, 2, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_361 :
    pcp034_evBoxOk 4
      ⟨15723, 16235, 512, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_362 :
    pcp034_evBoxOk 4
      ⟨16235, 16747, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_363 :
    pcp034_evBoxOk 4
      ⟨16747, 17259, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_364 :
    pcp034_evBoxOk 4
      ⟨17259, 17771, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_365 :
    pcp034_evBoxOk 4
      ⟨17771, 18283, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_366 :
    pcp034_evBoxOk 4
      ⟨18283, 18795, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_367 :
    pcp034_evBoxOk 4
      ⟨18795, 19307, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_368 :
    pcp034_evBoxOk 4
      ⟨19307, 19819, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_369 :
    pcp034_evBoxOk 4
      ⟨19819, 20331, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_370 :
    pcp034_evBoxOk 4
      ⟨20331, 20843, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_371 :
    pcp034_evBoxOk 4
      ⟨20843, 21355, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_372 :
    pcp034_evBoxOk 4
      ⟨21355, 21867, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_373 :
    pcp034_evBoxOk 4
      ⟨21867, 22379, 512, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_374 :
    pcp034_evBoxOk 4
      ⟨22379, 22891, 512, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_375 :
    pcp034_evBoxOk 4
      ⟨22891, 23403, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_376 :
    pcp034_evBoxOk 4
      ⟨23403, 23915, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp034_ev4_s1_377 :
    pcp034_evBoxOk 4
      ⟨23915, 24576, 512, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp034_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨2682, 2683, 512, 26, 8, 2⟩, ⟨2683, 2685, 512, 26, 8, 2⟩, ⟨2685, 2687, 512, 26, 8, 2⟩,
   ⟨2687, 2689, 512, 26, 8, 2⟩, ⟨2689, 2691, 512, 26, 7, 2⟩, ⟨2691, 2695, 512, 22, 8, 2⟩,
   ⟨2695, 2699, 512, 22, 7, 2⟩, ⟨2699, 2703, 512, 22, 7, 2⟩, ⟨2703, 2707, 512, 22, 8, 1⟩,
   ⟨2707, 2711, 512, 22, 7, 1⟩, ⟨2711, 2715, 512, 22, 7, 1⟩, ⟨2715, 2723, 512, 22, 7, 2⟩,
   ⟨2723, 2731, 512, 22, 7, 2⟩, ⟨2731, 2739, 512, 22, 7, 1⟩, ⟨2739, 2747, 512, 22, 7, 1⟩,
   ⟨2747, 2755, 512, 22, 6, 1⟩, ⟨2755, 2763, 512, 22, 6, 1⟩, ⟨2763, 2771, 512, 22, 6, 1⟩,
   ⟨2771, 2779, 512, 22, 6, 1⟩, ⟨2779, 2787, 512, 22, 6, 1⟩, ⟨2787, 2795, 512, 22, 6, 1⟩,
   ⟨2795, 2811, 512, 22, 7, 2⟩, ⟨2811, 2827, 512, 22, 7, 1⟩, ⟨2827, 2843, 512, 22, 6, 1⟩,
   ⟨2843, 2859, 512, 22, 6, 1⟩, ⟨2859, 2875, 512, 22, 6, 1⟩, ⟨2875, 2891, 512, 22, 6, 1⟩,
   ⟨2891, 2907, 512, 22, 6, 1⟩, ⟨2907, 2923, 512, 22, 6, 1⟩, ⟨2923, 2939, 512, 22, 6, 1⟩,
   ⟨2939, 2955, 512, 22, 6, 1⟩, ⟨2955, 2971, 512, 22, 6, 1⟩, ⟨2971, 2987, 512, 22, 6, 1⟩,
   ⟨2987, 3003, 512, 22, 6, 1⟩, ⟨3003, 3019, 512, 22, 6, 1⟩, ⟨3019, 3035, 512, 22, 6, 1⟩,
   ⟨3035, 3051, 512, 22, 6, 1⟩, ⟨3051, 3067, 512, 22, 6, 1⟩, ⟨3067, 3083, 512, 22, 6, 1⟩,
   ⟨3083, 3099, 512, 21, 6, 1⟩, ⟨3099, 3115, 512, 21, 7, 1⟩, ⟨3115, 3131, 512, 21, 7, 1⟩,
   ⟨3131, 3147, 512, 21, 7, 2⟩, ⟨3147, 3163, 512, 21, 7, 2⟩, ⟨3163, 3179, 512, 21, 7, 2⟩,
   ⟨3179, 3187, 512, 21, 6, 1⟩, ⟨3187, 3195, 512, 21, 6, 1⟩, ⟨3195, 3203, 512, 21, 6, 1⟩,
   ⟨3203, 3211, 512, 21, 6, 1⟩, ⟨3211, 3219, 512, 21, 6, 1⟩, ⟨3219, 3227, 512, 21, 6, 1⟩,
   ⟨3227, 3235, 512, 21, 6, 1⟩, ⟨3235, 3243, 512, 21, 6, 1⟩, ⟨3243, 3251, 512, 21, 6, 1⟩,
   ⟨3251, 3259, 512, 21, 6, 1⟩, ⟨3259, 3267, 512, 21, 6, 1⟩, ⟨3267, 3275, 512, 21, 6, 1⟩,
   ⟨3275, 3283, 512, 21, 6, 1⟩, ⟨3283, 3291, 512, 21, 6, 1⟩, ⟨3291, 3299, 512, 21, 6, 1⟩]
def pcp034_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨3299, 3307, 512, 21, 6, 1⟩, ⟨3307, 3315, 512, 21, 6, 1⟩, ⟨3315, 3323, 512, 21, 6, 1⟩,
   ⟨3323, 3331, 512, 21, 6, 1⟩, ⟨3331, 3339, 512, 21, 6, 1⟩, ⟨3339, 3347, 512, 21, 6, 1⟩,
   ⟨3347, 3355, 512, 21, 6, 1⟩, ⟨3355, 3363, 512, 21, 6, 1⟩, ⟨3363, 3371, 512, 21, 6, 1⟩,
   ⟨3371, 3379, 512, 21, 6, 1⟩, ⟨3379, 3387, 512, 21, 6, 1⟩, ⟨3387, 3395, 512, 21, 6, 1⟩,
   ⟨3395, 3403, 512, 21, 6, 1⟩, ⟨3403, 3411, 512, 21, 6, 1⟩, ⟨3411, 3419, 512, 21, 6, 1⟩,
   ⟨3419, 3427, 512, 21, 6, 1⟩, ⟨3427, 3435, 512, 21, 6, 1⟩, ⟨3435, 3443, 512, 21, 6, 1⟩,
   ⟨3443, 3451, 512, 21, 6, 1⟩, ⟨3451, 3459, 512, 21, 6, 1⟩, ⟨3459, 3467, 512, 21, 6, 1⟩,
   ⟨3467, 3475, 512, 21, 6, 1⟩, ⟨3475, 3483, 512, 21, 6, 1⟩, ⟨3483, 3491, 512, 21, 6, 1⟩,
   ⟨3491, 3499, 512, 21, 6, 1⟩, ⟨3499, 3507, 512, 21, 6, 1⟩, ⟨3507, 3515, 512, 21, 6, 1⟩,
   ⟨3515, 3523, 512, 21, 6, 1⟩, ⟨3523, 3531, 512, 21, 6, 1⟩, ⟨3531, 3539, 512, 21, 6, 1⟩,
   ⟨3539, 3547, 512, 21, 6, 1⟩, ⟨3547, 3555, 512, 21, 6, 1⟩, ⟨3555, 3563, 512, 21, 6, 1⟩,
   ⟨3563, 3571, 512, 21, 6, 1⟩, ⟨3571, 3579, 512, 21, 6, 1⟩, ⟨3579, 3587, 512, 21, 6, 1⟩,
   ⟨3587, 3595, 512, 21, 6, 1⟩, ⟨3595, 3603, 512, 21, 6, 1⟩, ⟨3603, 3611, 512, 21, 6, 1⟩,
   ⟨3611, 3619, 512, 21, 6, 1⟩, ⟨3619, 3627, 512, 21, 6, 1⟩, ⟨3627, 3635, 512, 21, 6, 1⟩,
   ⟨3635, 3643, 512, 21, 6, 1⟩, ⟨3643, 3651, 512, 21, 6, 1⟩, ⟨3651, 3659, 512, 21, 6, 1⟩,
   ⟨3659, 3667, 512, 21, 6, 1⟩, ⟨3667, 3675, 512, 21, 6, 1⟩, ⟨3675, 3683, 512, 21, 6, 1⟩,
   ⟨3683, 3691, 512, 21, 6, 1⟩, ⟨3691, 3699, 512, 21, 6, 1⟩, ⟨3699, 3707, 512, 21, 6, 1⟩,
   ⟨3707, 3715, 512, 21, 6, 1⟩, ⟨3715, 3723, 512, 21, 6, 1⟩, ⟨3723, 3731, 512, 21, 6, 1⟩,
   ⟨3731, 3739, 512, 21, 6, 1⟩, ⟨3739, 3747, 512, 21, 6, 1⟩, ⟨3747, 3755, 512, 21, 6, 1⟩,
   ⟨3755, 3763, 512, 21, 6, 1⟩, ⟨3763, 3771, 512, 21, 6, 1⟩, ⟨3771, 3779, 512, 21, 6, 1⟩]
def pcp034_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨3779, 3787, 512, 21, 6, 1⟩, ⟨3787, 3795, 512, 21, 6, 1⟩, ⟨3795, 3803, 512, 21, 6, 1⟩,
   ⟨3803, 3811, 512, 21, 6, 1⟩, ⟨3811, 3819, 512, 21, 6, 1⟩, ⟨3819, 3827, 512, 21, 6, 1⟩,
   ⟨3827, 3835, 512, 21, 6, 1⟩, ⟨3835, 3843, 512, 21, 6, 1⟩, ⟨3843, 3851, 512, 21, 6, 1⟩,
   ⟨3851, 3859, 512, 21, 6, 1⟩, ⟨3859, 3867, 512, 21, 6, 1⟩, ⟨3867, 3875, 512, 21, 6, 1⟩,
   ⟨3875, 3883, 512, 21, 6, 1⟩, ⟨3883, 3891, 512, 21, 6, 1⟩, ⟨3891, 3899, 512, 21, 6, 1⟩,
   ⟨3899, 3907, 512, 21, 6, 1⟩, ⟨3907, 3915, 512, 21, 6, 1⟩, ⟨3915, 3923, 512, 21, 6, 1⟩,
   ⟨3923, 3931, 512, 21, 6, 1⟩, ⟨3931, 3939, 512, 21, 6, 1⟩, ⟨3939, 3947, 512, 21, 6, 1⟩,
   ⟨3947, 3955, 512, 21, 6, 1⟩, ⟨3955, 3963, 512, 21, 6, 1⟩, ⟨3963, 3971, 512, 21, 6, 1⟩,
   ⟨3971, 3979, 512, 21, 6, 1⟩, ⟨3979, 3987, 512, 21, 6, 1⟩, ⟨3987, 3995, 512, 21, 6, 1⟩,
   ⟨3995, 4003, 512, 21, 6, 1⟩, ⟨4003, 4011, 512, 21, 6, 1⟩, ⟨4011, 4019, 512, 21, 6, 1⟩,
   ⟨4019, 4027, 512, 21, 6, 1⟩, ⟨4027, 4035, 512, 21, 6, 1⟩, ⟨4035, 4043, 512, 21, 6, 1⟩,
   ⟨4043, 4051, 512, 21, 6, 1⟩, ⟨4051, 4059, 512, 21, 6, 1⟩, ⟨4059, 4067, 512, 21, 6, 1⟩,
   ⟨4067, 4075, 512, 21, 6, 1⟩, ⟨4075, 4083, 512, 21, 6, 1⟩, ⟨4083, 4091, 512, 21, 6, 1⟩,
   ⟨4091, 4099, 512, 21, 6, 1⟩, ⟨4099, 4107, 512, 20, 6, 1⟩, ⟨4107, 4115, 512, 20, 6, 1⟩,
   ⟨4115, 4123, 512, 20, 6, 1⟩, ⟨4123, 4131, 512, 20, 6, 1⟩, ⟨4131, 4139, 512, 20, 6, 1⟩,
   ⟨4139, 4147, 512, 20, 6, 1⟩, ⟨4147, 4155, 512, 20, 6, 1⟩, ⟨4155, 4163, 512, 20, 6, 1⟩,
   ⟨4163, 4171, 512, 20, 6, 1⟩, ⟨4171, 4179, 512, 20, 6, 1⟩, ⟨4179, 4187, 512, 20, 6, 1⟩,
   ⟨4187, 4195, 512, 20, 6, 1⟩, ⟨4195, 4203, 512, 20, 6, 1⟩, ⟨4203, 4211, 512, 20, 6, 1⟩,
   ⟨4211, 4219, 512, 20, 6, 1⟩, ⟨4219, 4227, 512, 20, 6, 1⟩, ⟨4227, 4235, 512, 20, 6, 1⟩,
   ⟨4235, 4243, 512, 20, 6, 1⟩, ⟨4243, 4251, 512, 20, 6, 1⟩, ⟨4251, 4259, 512, 20, 6, 1⟩]
def pcp034_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨4259, 4267, 512, 20, 6, 1⟩, ⟨4267, 4275, 512, 20, 6, 1⟩, ⟨4275, 4283, 512, 20, 6, 1⟩,
   ⟨4283, 4291, 512, 20, 6, 1⟩, ⟨4291, 4299, 512, 20, 6, 1⟩, ⟨4299, 4307, 512, 20, 6, 1⟩,
   ⟨4307, 4315, 512, 20, 6, 1⟩, ⟨4315, 4323, 512, 20, 6, 1⟩, ⟨4323, 4331, 512, 20, 6, 1⟩,
   ⟨4331, 4339, 512, 20, 6, 1⟩, ⟨4339, 4347, 512, 20, 6, 1⟩, ⟨4347, 4355, 512, 20, 6, 1⟩,
   ⟨4355, 4363, 512, 20, 6, 1⟩, ⟨4363, 4371, 512, 20, 6, 1⟩, ⟨4371, 4379, 512, 20, 6, 1⟩,
   ⟨4379, 4387, 512, 20, 6, 1⟩, ⟨4387, 4395, 512, 20, 6, 1⟩, ⟨4395, 4403, 512, 20, 6, 1⟩,
   ⟨4403, 4411, 512, 20, 6, 1⟩, ⟨4411, 4419, 512, 20, 6, 1⟩, ⟨4419, 4427, 512, 20, 6, 1⟩,
   ⟨4427, 4435, 512, 20, 6, 1⟩, ⟨4435, 4443, 512, 20, 6, 1⟩, ⟨4443, 4451, 512, 20, 6, 1⟩,
   ⟨4451, 4459, 512, 20, 6, 1⟩, ⟨4459, 4467, 512, 20, 6, 1⟩, ⟨4467, 4475, 512, 20, 6, 1⟩,
   ⟨4475, 4483, 512, 20, 6, 1⟩, ⟨4483, 4491, 512, 20, 6, 1⟩, ⟨4491, 4499, 512, 20, 6, 1⟩,
   ⟨4499, 4507, 512, 20, 6, 1⟩, ⟨4507, 4515, 512, 20, 6, 1⟩, ⟨4515, 4523, 512, 20, 6, 1⟩,
   ⟨4523, 4531, 512, 20, 6, 1⟩, ⟨4531, 4539, 512, 20, 6, 1⟩, ⟨4539, 4555, 512, 20, 8, 2⟩,
   ⟨4555, 4571, 512, 20, 7, 2⟩, ⟨4571, 4587, 512, 20, 7, 2⟩, ⟨4587, 4603, 512, 20, 7, 2⟩,
   ⟨4603, 4619, 512, 20, 6, 2⟩, ⟨4619, 4635, 512, 20, 6, 2⟩, ⟨4635, 4651, 512, 20, 6, 2⟩,
   ⟨4651, 4667, 512, 20, 6, 2⟩, ⟨4667, 4683, 512, 20, 6, 2⟩, ⟨4683, 4699, 512, 20, 6, 2⟩,
   ⟨4699, 4715, 512, 20, 7, 1⟩, ⟨4715, 4731, 512, 20, 7, 1⟩, ⟨4731, 4747, 512, 20, 6, 1⟩,
   ⟨4747, 4763, 512, 20, 6, 1⟩, ⟨4763, 4779, 512, 20, 6, 1⟩, ⟨4779, 4795, 512, 20, 6, 1⟩,
   ⟨4795, 4811, 512, 20, 6, 1⟩, ⟨4811, 4827, 512, 20, 6, 1⟩, ⟨4827, 4843, 512, 20, 6, 1⟩,
   ⟨4843, 4859, 512, 20, 6, 1⟩, ⟨4859, 4875, 512, 20, 6, 1⟩, ⟨4875, 4891, 512, 20, 6, 1⟩,
   ⟨4891, 4907, 512, 20, 6, 1⟩, ⟨4907, 4923, 512, 20, 6, 1⟩, ⟨4923, 4939, 512, 20, 6, 1⟩]
def pcp034_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨4939, 4955, 512, 20, 6, 1⟩, ⟨4955, 4971, 512, 20, 6, 1⟩, ⟨4971, 4987, 512, 20, 6, 1⟩,
   ⟨4987, 5003, 512, 20, 6, 1⟩, ⟨5003, 5019, 512, 20, 6, 1⟩, ⟨5019, 5035, 512, 20, 5, 1⟩,
   ⟨5035, 5051, 512, 20, 5, 1⟩, ⟨5051, 5067, 512, 20, 5, 1⟩, ⟨5067, 5083, 512, 20, 5, 1⟩,
   ⟨5083, 5099, 512, 20, 5, 1⟩, ⟨5099, 5115, 512, 20, 5, 1⟩, ⟨5115, 5131, 512, 20, 5, 1⟩,
   ⟨5131, 5147, 512, 19, 5, 1⟩, ⟨5147, 5163, 512, 19, 5, 1⟩, ⟨5163, 5179, 512, 19, 5, 1⟩,
   ⟨5179, 5195, 512, 19, 5, 1⟩, ⟨5195, 5211, 512, 19, 5, 1⟩, ⟨5211, 5227, 512, 19, 5, 1⟩,
   ⟨5227, 5243, 512, 19, 5, 1⟩, ⟨5243, 5259, 512, 19, 5, 1⟩, ⟨5259, 5275, 512, 19, 5, 1⟩,
   ⟨5275, 5291, 512, 19, 5, 1⟩, ⟨5291, 5307, 512, 19, 5, 1⟩, ⟨5307, 5323, 512, 19, 5, 1⟩,
   ⟨5323, 5339, 512, 19, 5, 1⟩, ⟨5339, 5355, 512, 19, 5, 1⟩, ⟨5355, 5371, 512, 19, 5, 1⟩,
   ⟨5371, 5387, 512, 19, 5, 1⟩, ⟨5387, 5403, 512, 19, 5, 1⟩, ⟨5403, 5419, 512, 19, 5, 1⟩,
   ⟨5419, 5435, 512, 19, 5, 1⟩, ⟨5435, 5451, 512, 19, 5, 1⟩, ⟨5451, 5483, 512, 19, 6, 2⟩,
   ⟨5483, 5515, 512, 19, 6, 1⟩, ⟨5515, 5547, 512, 19, 5, 1⟩, ⟨5547, 5579, 512, 19, 5, 1⟩,
   ⟨5579, 5611, 512, 19, 5, 1⟩, ⟨5611, 5643, 512, 19, 5, 1⟩, ⟨5643, 5675, 512, 19, 5, 1⟩,
   ⟨5675, 5707, 512, 19, 5, 1⟩, ⟨5707, 5739, 512, 19, 5, 1⟩, ⟨5739, 5771, 512, 19, 5, 1⟩,
   ⟨5771, 5803, 512, 19, 5, 1⟩, ⟨5803, 5835, 512, 19, 4, 1⟩, ⟨5835, 5867, 512, 19, 4, 1⟩,
   ⟨5867, 5899, 512, 19, 4, 1⟩, ⟨5899, 5931, 512, 19, 4, 1⟩, ⟨5931, 5963, 512, 19, 4, 1⟩,
   ⟨5963, 5995, 512, 19, 4, 1⟩, ⟨5995, 6027, 512, 19, 4, 1⟩, ⟨6027, 6059, 512, 19, 4, 1⟩,
   ⟨6059, 6091, 512, 19, 4, 1⟩, ⟨6091, 6123, 512, 19, 4, 1⟩, ⟨6123, 6155, 512, 19, 4, 1⟩,
   ⟨6155, 6187, 512, 18, 4, 1⟩, ⟨6187, 6219, 512, 18, 4, 1⟩, ⟨6219, 6251, 512, 18, 4, 1⟩,
   ⟨6251, 6315, 512, 18, 5, 1⟩, ⟨6315, 6379, 512, 18, 5, 1⟩, ⟨6379, 6443, 512, 18, 4, 1⟩]
def pcp034_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨6443, 6507, 512, 18, 4, 1⟩, ⟨6507, 6571, 512, 18, 4, 1⟩, ⟨6571, 6635, 512, 18, 4, 1⟩,
   ⟨6635, 6699, 512, 18, 4, 1⟩, ⟨6699, 6763, 512, 18, 4, 1⟩, ⟨6763, 6827, 512, 18, 4, 1⟩,
   ⟨6827, 6891, 512, 18, 4, 1⟩, ⟨6891, 6955, 512, 18, 4, 1⟩, ⟨6955, 7019, 512, 18, 4, 1⟩,
   ⟨7019, 7083, 512, 18, 4, 1⟩, ⟨7083, 7147, 512, 18, 4, 1⟩, ⟨7147, 7211, 512, 18, 4, 1⟩,
   ⟨7211, 7275, 512, 17, 4, 1⟩, ⟨7275, 7339, 512, 17, 3, 1⟩, ⟨7339, 7403, 512, 17, 3, 1⟩,
   ⟨7403, 7467, 512, 17, 3, 1⟩, ⟨7467, 7531, 512, 17, 3, 1⟩, ⟨7531, 7595, 512, 17, 3, 1⟩,
   ⟨7595, 7659, 512, 17, 3, 1⟩, ⟨7659, 7787, 512, 17, 4, 1⟩, ⟨7787, 7915, 512, 17, 4, 1⟩,
   ⟨7915, 8043, 512, 17, 4, 1⟩, ⟨8043, 8171, 512, 17, 4, 1⟩, ⟨8171, 8299, 512, 17, 4, 1⟩,
   ⟨8299, 8427, 512, 16, 3, 1⟩, ⟨8427, 8555, 512, 16, 3, 1⟩, ⟨8555, 8683, 512, 16, 3, 1⟩,
   ⟨8683, 8811, 512, 16, 3, 1⟩, ⟨8811, 8939, 512, 16, 3, 1⟩, ⟨8939, 9067, 512, 16, 3, 1⟩,
   ⟨9067, 9195, 512, 16, 3, 1⟩, ⟨9195, 9323, 512, 16, 3, 1⟩, ⟨9323, 9451, 512, 15, 3, 1⟩,
   ⟨9451, 9579, 512, 15, 3, 1⟩, ⟨9579, 9707, 512, 15, 3, 1⟩, ⟨9707, 9835, 512, 15, 3, 1⟩,
   ⟨9835, 9963, 512, 15, 3, 1⟩, ⟨9963, 10091, 512, 15, 3, 1⟩, ⟨10091, 10219, 512, 15, 3, 1⟩,
   ⟨10219, 10347, 512, 15, 3, 1⟩, ⟨10347, 10603, 512, 14, 4, 1⟩, ⟨10603, 10859, 512, 14, 4, 1⟩,
   ⟨10859, 11115, 512, 14, 3, 1⟩, ⟨11115, 11371, 512, 14, 3, 1⟩, ⟨11371, 11627, 512, 13, 3, 1⟩,
   ⟨11627, 11883, 512, 13, 3, 1⟩, ⟨11883, 12139, 512, 13, 3, 1⟩, ⟨12139, 12395, 512, 13, 3, 1⟩,
   ⟨12395, 12651, 512, 12, 3, 1⟩, ⟨12651, 12907, 512, 12, 3, 1⟩, ⟨12907, 13163, 512, 12, 3, 1⟩,
   ⟨13163, 13419, 512, 12, 3, 1⟩, ⟨13419, 13675, 512, 11, 3, 1⟩, ⟨13675, 13931, 512, 11, 3, 1⟩,
   ⟨13931, 14187, 512, 11, 3, 1⟩, ⟨14187, 14443, 512, 11, 3, 1⟩, ⟨14443, 14699, 512, 10, 3, 1⟩,
   ⟨14699, 14955, 512, 10, 3, 1⟩, ⟨14955, 15211, 512, 10, 3, 1⟩, ⟨15211, 15467, 512, 10, 3, 1⟩]
def pcp034_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨15467, 15723, 512, 9, 2, 1⟩, ⟨15723, 16235, 512, 9, 4, 1⟩, ⟨16235, 16747, 512, 9, 3, 1⟩,
   ⟨16747, 17259, 512, 8, 3, 1⟩, ⟨17259, 17771, 512, 8, 3, 1⟩, ⟨17771, 18283, 512, 7, 3, 1⟩,
   ⟨18283, 18795, 512, 7, 3, 1⟩, ⟨18795, 19307, 512, 6, 3, 1⟩, ⟨19307, 19819, 512, 6, 3, 1⟩,
   ⟨19819, 20331, 512, 5, 3, 1⟩, ⟨20331, 20843, 512, 5, 3, 1⟩, ⟨20843, 21355, 512, 4, 3, 1⟩,
   ⟨21355, 21867, 512, 4, 3, 1⟩, ⟨21867, 22379, 512, 3, 3, 1⟩, ⟨22379, 22891, 512, 3, 2, 1⟩,
   ⟨22891, 23403, 512, 2, 2, 1⟩, ⟨23403, 23915, 512, 2, 2, 1⟩, ⟨23915, 24576, 512, 1, 1, 1⟩]
def pcp034_ev4_s1_boxes : List EvenFastBox :=
  pcp034_ev4_s1_boxes_c0 ++ pcp034_ev4_s1_boxes_c1 ++ pcp034_ev4_s1_boxes_c2 ++
  pcp034_ev4_s1_boxes_c3 ++ pcp034_ev4_s1_boxes_c4 ++ pcp034_ev4_s1_boxes_c5 ++
  pcp034_ev4_s1_boxes_c6
private theorem pcp034_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      3299 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      2682 512 (pcp034_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_59 <|
  hr
private theorem pcp034_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      3779 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      3299 512 (pcp034_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_119 <|
  hr
private theorem pcp034_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      4259 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      3779 512 (pcp034_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_179 <|
  hr
private theorem pcp034_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      4939 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      4259 512 (pcp034_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_239 <|
  hr
private theorem pcp034_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      6443 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      4939 512 (pcp034_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_299 <|
  hr
private theorem pcp034_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      15467 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      6443 512 (pcp034_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_359 <|
  hr
private theorem pcp034_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      15467 512 pcp034_ev4_s1_boxes_c6 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp034_ev4_s1_377 <|
  checkEvenSegFast_nil (by decide)
theorem pcp034_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp034_m11 pcp034_m12 pcp034_m22
      pcp034_m11Col pcp034_m12Col pcp034_m22Col
      pcp034_hsI pcp034_hσI pcp034_heI
      4 48 1 24576 512
      2682 512 pcp034_ev4_s1_boxes = true :=
  pcp034_ev4_s1_ok_s0 <|
  pcp034_ev4_s1_ok_s1 <|
  pcp034_ev4_s1_ok_s2 <|
  pcp034_ev4_s1_ok_s3 <|
  pcp034_ev4_s1_ok_s4 <|
  pcp034_ev4_s1_ok_s5 <|
  pcp034_ev4_s1_ok_last

theorem pcp034_ev4_s1 :
    OnRect 515 517 1320 1330 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 4
        2682 512 24576 512) :=
  pcp034_evenSeg 4 2682 512 (by decide) 24576 512 (by decide)
    pcp034_ev4_s1_boxes rfl pcp034_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
