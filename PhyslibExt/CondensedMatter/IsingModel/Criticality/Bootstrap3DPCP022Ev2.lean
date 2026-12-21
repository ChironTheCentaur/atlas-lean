/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Even Continuum Chunk 2 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_ev4_s0_0 :
    pcp022_evBoxOk 4
      ⟨321, 323, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_1 :
    pcp022_evBoxOk 4
      ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_2 :
    pcp022_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_3 :
    pcp022_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_4 :
    pcp022_evBoxOk 4
      ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_5 :
    pcp022_evBoxOk 4
      ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_6 :
    pcp022_evBoxOk 4
      ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_7 :
    pcp022_evBoxOk 4
      ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_8 :
    pcp022_evBoxOk 4
      ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_9 :
    pcp022_evBoxOk 4
      ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_10 :
    pcp022_evBoxOk 4
      ⟨335, 336, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_11 :
    pcp022_evBoxOk 4
      ⟨336, 337, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_12 :
    pcp022_evBoxOk 4
      ⟨674, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_13 :
    pcp022_evBoxOk 4
      ⟨675, 676, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_14 :
    pcp022_evBoxOk 4
      ⟨676, 677, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_15 :
    pcp022_evBoxOk 4
      ⟨677, 678, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_16 :
    pcp022_evBoxOk 4
      ⟨1356, 1357, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_17 :
    pcp022_evBoxOk 4
      ⟨1357, 1358, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s0_18 :
    pcp022_evBoxOk 4
      ⟨2716, 2717, 512, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp022_ev4_s0_boxes : List EvenFastBox :=
  [⟨321, 323, 64, 22, 7, 1⟩, ⟨323, 325, 64, 22, 6, 1⟩, ⟨325, 327, 64, 22, 6, 1⟩,
   ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 330, 64, 22, 6, 1⟩, ⟨330, 331, 64, 22, 6, 1⟩,
   ⟨331, 332, 64, 22, 6, 1⟩, ⟨332, 333, 64, 22, 6, 1⟩, ⟨333, 334, 64, 22, 6, 1⟩,
   ⟨334, 335, 64, 22, 7, 1⟩, ⟨335, 336, 64, 22, 7, 1⟩, ⟨336, 337, 64, 22, 7, 2⟩,
   ⟨674, 675, 128, 22, 7, 1⟩, ⟨675, 676, 128, 22, 7, 1⟩, ⟨676, 677, 128, 22, 7, 2⟩,
   ⟨677, 678, 128, 22, 8, 2⟩, ⟨1356, 1357, 256, 26, 7, 2⟩, ⟨1357, 1358, 256, 26, 8, 2⟩,
   ⟨2716, 2717, 512, 26, 8, 2⟩]
theorem pcp022_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 2717 512 321 64 pcp022_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp022_ev4_s0 :
    OnRect 5170 5184 13750 13835 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 4
        321 64 2717 512) :=
  pcp022_evenSeg 4 321 64 (by decide) 2717 512 (by decide)
    pcp022_ev4_s0_boxes rfl pcp022_ev4_s0_ok

theorem pcp022_ev4_s1_0 :
    pcp022_evBoxOk 4
      ⟨2749, 2751, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_1 :
    pcp022_evBoxOk 4
      ⟨2751, 2753, 512, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_2 :
    pcp022_evBoxOk 4
      ⟨2753, 2757, 512, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_3 :
    pcp022_evBoxOk 4
      ⟨2757, 2761, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_4 :
    pcp022_evBoxOk 4
      ⟨2761, 2765, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_5 :
    pcp022_evBoxOk 4
      ⟨2765, 2769, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_6 :
    pcp022_evBoxOk 4
      ⟨2769, 2773, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_7 :
    pcp022_evBoxOk 4
      ⟨2773, 2781, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_8 :
    pcp022_evBoxOk 4
      ⟨2781, 2789, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_9 :
    pcp022_evBoxOk 4
      ⟨2789, 2797, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_10 :
    pcp022_evBoxOk 4
      ⟨2797, 2805, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_11 :
    pcp022_evBoxOk 4
      ⟨2805, 2813, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_12 :
    pcp022_evBoxOk 4
      ⟨2813, 2821, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_13 :
    pcp022_evBoxOk 4
      ⟨2821, 2829, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_14 :
    pcp022_evBoxOk 4
      ⟨2829, 2837, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_15 :
    pcp022_evBoxOk 4
      ⟨2837, 2845, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_16 :
    pcp022_evBoxOk 4
      ⟨2845, 2853, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_17 :
    pcp022_evBoxOk 4
      ⟨2853, 2869, 512, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_18 :
    pcp022_evBoxOk 4
      ⟨2869, 2885, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_19 :
    pcp022_evBoxOk 4
      ⟨2885, 2901, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_20 :
    pcp022_evBoxOk 4
      ⟨2901, 2917, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_21 :
    pcp022_evBoxOk 4
      ⟨2917, 2933, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_22 :
    pcp022_evBoxOk 4
      ⟨2933, 2949, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_23 :
    pcp022_evBoxOk 4
      ⟨2949, 2965, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_24 :
    pcp022_evBoxOk 4
      ⟨2965, 2981, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_25 :
    pcp022_evBoxOk 4
      ⟨2981, 2997, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_26 :
    pcp022_evBoxOk 4
      ⟨2997, 3013, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_27 :
    pcp022_evBoxOk 4
      ⟨3013, 3029, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_28 :
    pcp022_evBoxOk 4
      ⟨3029, 3045, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_29 :
    pcp022_evBoxOk 4
      ⟨3045, 3061, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_30 :
    pcp022_evBoxOk 4
      ⟨3061, 3077, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_31 :
    pcp022_evBoxOk 4
      ⟨3077, 3093, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_32 :
    pcp022_evBoxOk 4
      ⟨3093, 3109, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_33 :
    pcp022_evBoxOk 4
      ⟨3109, 3125, 512, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_34 :
    pcp022_evBoxOk 4
      ⟨3125, 3141, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_35 :
    pcp022_evBoxOk 4
      ⟨3141, 3157, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_36 :
    pcp022_evBoxOk 4
      ⟨3157, 3173, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_37 :
    pcp022_evBoxOk 4
      ⟨3173, 3189, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_38 :
    pcp022_evBoxOk 4
      ⟨3189, 3205, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_39 :
    pcp022_evBoxOk 4
      ⟨3205, 3221, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_40 :
    pcp022_evBoxOk 4
      ⟨3221, 3237, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_41 :
    pcp022_evBoxOk 4
      ⟨3237, 3253, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_42 :
    pcp022_evBoxOk 4
      ⟨3253, 3269, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_43 :
    pcp022_evBoxOk 4
      ⟨3269, 3285, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_44 :
    pcp022_evBoxOk 4
      ⟨3285, 3301, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_45 :
    pcp022_evBoxOk 4
      ⟨3301, 3317, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_46 :
    pcp022_evBoxOk 4
      ⟨3317, 3325, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_47 :
    pcp022_evBoxOk 4
      ⟨3325, 3333, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_48 :
    pcp022_evBoxOk 4
      ⟨3333, 3341, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_49 :
    pcp022_evBoxOk 4
      ⟨3341, 3349, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_50 :
    pcp022_evBoxOk 4
      ⟨3349, 3357, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_51 :
    pcp022_evBoxOk 4
      ⟨3357, 3365, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_52 :
    pcp022_evBoxOk 4
      ⟨3365, 3373, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_53 :
    pcp022_evBoxOk 4
      ⟨3373, 3381, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_54 :
    pcp022_evBoxOk 4
      ⟨3381, 3389, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_55 :
    pcp022_evBoxOk 4
      ⟨3389, 3397, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_56 :
    pcp022_evBoxOk 4
      ⟨3397, 3405, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_57 :
    pcp022_evBoxOk 4
      ⟨3405, 3413, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_58 :
    pcp022_evBoxOk 4
      ⟨3413, 3421, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_59 :
    pcp022_evBoxOk 4
      ⟨3421, 3429, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_60 :
    pcp022_evBoxOk 4
      ⟨3429, 3437, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_61 :
    pcp022_evBoxOk 4
      ⟨3437, 3445, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_62 :
    pcp022_evBoxOk 4
      ⟨3445, 3453, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_63 :
    pcp022_evBoxOk 4
      ⟨3453, 3461, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_64 :
    pcp022_evBoxOk 4
      ⟨3461, 3469, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_65 :
    pcp022_evBoxOk 4
      ⟨3469, 3477, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_66 :
    pcp022_evBoxOk 4
      ⟨3477, 3485, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_67 :
    pcp022_evBoxOk 4
      ⟨3485, 3493, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_68 :
    pcp022_evBoxOk 4
      ⟨3493, 3501, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_69 :
    pcp022_evBoxOk 4
      ⟨3501, 3505, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_70 :
    pcp022_evBoxOk 4
      ⟨3505, 3509, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_71 :
    pcp022_evBoxOk 4
      ⟨3509, 3513, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_72 :
    pcp022_evBoxOk 4
      ⟨3513, 3517, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_73 :
    pcp022_evBoxOk 4
      ⟨3517, 3521, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_74 :
    pcp022_evBoxOk 4
      ⟨3521, 3525, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_75 :
    pcp022_evBoxOk 4
      ⟨3525, 3529, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_76 :
    pcp022_evBoxOk 4
      ⟨3529, 3533, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_77 :
    pcp022_evBoxOk 4
      ⟨3533, 3537, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_78 :
    pcp022_evBoxOk 4
      ⟨3537, 3541, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_79 :
    pcp022_evBoxOk 4
      ⟨3541, 3545, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_80 :
    pcp022_evBoxOk 4
      ⟨3545, 3549, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_81 :
    pcp022_evBoxOk 4
      ⟨3549, 3553, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_82 :
    pcp022_evBoxOk 4
      ⟨3553, 3557, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_83 :
    pcp022_evBoxOk 4
      ⟨3557, 3561, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_84 :
    pcp022_evBoxOk 4
      ⟨3561, 3565, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_85 :
    pcp022_evBoxOk 4
      ⟨3565, 3569, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_86 :
    pcp022_evBoxOk 4
      ⟨3569, 3573, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_87 :
    pcp022_evBoxOk 4
      ⟨3573, 3577, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_88 :
    pcp022_evBoxOk 4
      ⟨3577, 3581, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_89 :
    pcp022_evBoxOk 4
      ⟨3581, 3585, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_90 :
    pcp022_evBoxOk 4
      ⟨3585, 3589, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_91 :
    pcp022_evBoxOk 4
      ⟨3589, 3593, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_92 :
    pcp022_evBoxOk 4
      ⟨3593, 3597, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_93 :
    pcp022_evBoxOk 4
      ⟨3597, 3601, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_94 :
    pcp022_evBoxOk 4
      ⟨3601, 3605, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_95 :
    pcp022_evBoxOk 4
      ⟨3605, 3609, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_96 :
    pcp022_evBoxOk 4
      ⟨3609, 3613, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_97 :
    pcp022_evBoxOk 4
      ⟨3613, 3617, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_98 :
    pcp022_evBoxOk 4
      ⟨3617, 3621, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_99 :
    pcp022_evBoxOk 4
      ⟨3621, 3625, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_100 :
    pcp022_evBoxOk 4
      ⟨3625, 3629, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_101 :
    pcp022_evBoxOk 4
      ⟨3629, 3633, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_102 :
    pcp022_evBoxOk 4
      ⟨3633, 3637, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_103 :
    pcp022_evBoxOk 4
      ⟨3637, 3641, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_104 :
    pcp022_evBoxOk 4
      ⟨3641, 3645, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_105 :
    pcp022_evBoxOk 4
      ⟨3645, 3649, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_106 :
    pcp022_evBoxOk 4
      ⟨3649, 3653, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_107 :
    pcp022_evBoxOk 4
      ⟨3653, 3657, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_108 :
    pcp022_evBoxOk 4
      ⟨3657, 3661, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_109 :
    pcp022_evBoxOk 4
      ⟨3661, 3665, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_110 :
    pcp022_evBoxOk 4
      ⟨3665, 3669, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_111 :
    pcp022_evBoxOk 4
      ⟨3669, 3673, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_112 :
    pcp022_evBoxOk 4
      ⟨3673, 3677, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_113 :
    pcp022_evBoxOk 4
      ⟨3677, 3681, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_114 :
    pcp022_evBoxOk 4
      ⟨3681, 3685, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_115 :
    pcp022_evBoxOk 4
      ⟨3685, 3689, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_116 :
    pcp022_evBoxOk 4
      ⟨3689, 3693, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_117 :
    pcp022_evBoxOk 4
      ⟨3693, 3697, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_118 :
    pcp022_evBoxOk 4
      ⟨3697, 3701, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_119 :
    pcp022_evBoxOk 4
      ⟨3701, 3705, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_120 :
    pcp022_evBoxOk 4
      ⟨3705, 3709, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_121 :
    pcp022_evBoxOk 4
      ⟨3709, 3713, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_122 :
    pcp022_evBoxOk 4
      ⟨3713, 3717, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_123 :
    pcp022_evBoxOk 4
      ⟨3717, 3721, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_124 :
    pcp022_evBoxOk 4
      ⟨3721, 3725, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_125 :
    pcp022_evBoxOk 4
      ⟨3725, 3729, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_126 :
    pcp022_evBoxOk 4
      ⟨3729, 3733, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_127 :
    pcp022_evBoxOk 4
      ⟨3733, 3737, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_128 :
    pcp022_evBoxOk 4
      ⟨3737, 3741, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_129 :
    pcp022_evBoxOk 4
      ⟨3741, 3745, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_130 :
    pcp022_evBoxOk 4
      ⟨3745, 3749, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_131 :
    pcp022_evBoxOk 4
      ⟨3749, 3753, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_132 :
    pcp022_evBoxOk 4
      ⟨3753, 3757, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_133 :
    pcp022_evBoxOk 4
      ⟨3757, 3761, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_134 :
    pcp022_evBoxOk 4
      ⟨3761, 3765, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_135 :
    pcp022_evBoxOk 4
      ⟨3765, 3769, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_136 :
    pcp022_evBoxOk 4
      ⟨3769, 3773, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_137 :
    pcp022_evBoxOk 4
      ⟨3773, 3777, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_138 :
    pcp022_evBoxOk 4
      ⟨3777, 3781, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_139 :
    pcp022_evBoxOk 4
      ⟨3781, 3785, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_140 :
    pcp022_evBoxOk 4
      ⟨3785, 3789, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_141 :
    pcp022_evBoxOk 4
      ⟨3789, 3793, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_142 :
    pcp022_evBoxOk 4
      ⟨3793, 3797, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_143 :
    pcp022_evBoxOk 4
      ⟨3797, 3801, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_144 :
    pcp022_evBoxOk 4
      ⟨3801, 3805, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_145 :
    pcp022_evBoxOk 4
      ⟨3805, 3809, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_146 :
    pcp022_evBoxOk 4
      ⟨3809, 3813, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_147 :
    pcp022_evBoxOk 4
      ⟨3813, 3817, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_148 :
    pcp022_evBoxOk 4
      ⟨3817, 3821, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_149 :
    pcp022_evBoxOk 4
      ⟨3821, 3825, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_150 :
    pcp022_evBoxOk 4
      ⟨3825, 3829, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_151 :
    pcp022_evBoxOk 4
      ⟨3829, 3833, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_152 :
    pcp022_evBoxOk 4
      ⟨3833, 3837, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_153 :
    pcp022_evBoxOk 4
      ⟨3837, 3841, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_154 :
    pcp022_evBoxOk 4
      ⟨3841, 3845, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_155 :
    pcp022_evBoxOk 4
      ⟨3845, 3849, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_156 :
    pcp022_evBoxOk 4
      ⟨3849, 3853, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_157 :
    pcp022_evBoxOk 4
      ⟨3853, 3857, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_158 :
    pcp022_evBoxOk 4
      ⟨3857, 3861, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_159 :
    pcp022_evBoxOk 4
      ⟨3861, 3865, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_160 :
    pcp022_evBoxOk 4
      ⟨3865, 3869, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_161 :
    pcp022_evBoxOk 4
      ⟨3869, 3873, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_162 :
    pcp022_evBoxOk 4
      ⟨3873, 3881, 512, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_163 :
    pcp022_evBoxOk 4
      ⟨3881, 3889, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_164 :
    pcp022_evBoxOk 4
      ⟨3889, 3897, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_165 :
    pcp022_evBoxOk 4
      ⟨3897, 3905, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_166 :
    pcp022_evBoxOk 4
      ⟨3905, 3913, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_167 :
    pcp022_evBoxOk 4
      ⟨3913, 3921, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_168 :
    pcp022_evBoxOk 4
      ⟨3921, 3929, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_169 :
    pcp022_evBoxOk 4
      ⟨3929, 3937, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_170 :
    pcp022_evBoxOk 4
      ⟨3937, 3945, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_171 :
    pcp022_evBoxOk 4
      ⟨3945, 3953, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_172 :
    pcp022_evBoxOk 4
      ⟨3953, 3961, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_173 :
    pcp022_evBoxOk 4
      ⟨3961, 3969, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_174 :
    pcp022_evBoxOk 4
      ⟨3969, 3977, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_175 :
    pcp022_evBoxOk 4
      ⟨3977, 3985, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_176 :
    pcp022_evBoxOk 4
      ⟨3985, 3993, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_177 :
    pcp022_evBoxOk 4
      ⟨3993, 4001, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_178 :
    pcp022_evBoxOk 4
      ⟨4001, 4009, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_179 :
    pcp022_evBoxOk 4
      ⟨4009, 4017, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_180 :
    pcp022_evBoxOk 4
      ⟨4017, 4025, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_181 :
    pcp022_evBoxOk 4
      ⟨4025, 4033, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_182 :
    pcp022_evBoxOk 4
      ⟨4033, 4041, 512, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_183 :
    pcp022_evBoxOk 4
      ⟨4041, 4049, 512, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_184 :
    pcp022_evBoxOk 4
      ⟨4049, 4057, 512, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_185 :
    pcp022_evBoxOk 4
      ⟨4057, 4065, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_186 :
    pcp022_evBoxOk 4
      ⟨4065, 4073, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_187 :
    pcp022_evBoxOk 4
      ⟨4073, 4081, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_188 :
    pcp022_evBoxOk 4
      ⟨4081, 4089, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_189 :
    pcp022_evBoxOk 4
      ⟨4089, 4097, 512, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_190 :
    pcp022_evBoxOk 4
      ⟨4097, 4105, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_191 :
    pcp022_evBoxOk 4
      ⟨4105, 4113, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_192 :
    pcp022_evBoxOk 4
      ⟨4113, 4121, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_193 :
    pcp022_evBoxOk 4
      ⟨4121, 4129, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_194 :
    pcp022_evBoxOk 4
      ⟨4129, 4137, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_195 :
    pcp022_evBoxOk 4
      ⟨4137, 4145, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_196 :
    pcp022_evBoxOk 4
      ⟨4145, 4153, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_197 :
    pcp022_evBoxOk 4
      ⟨4153, 4161, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_198 :
    pcp022_evBoxOk 4
      ⟨4161, 4169, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_199 :
    pcp022_evBoxOk 4
      ⟨4169, 4177, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_200 :
    pcp022_evBoxOk 4
      ⟨4177, 4185, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_201 :
    pcp022_evBoxOk 4
      ⟨4185, 4193, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_202 :
    pcp022_evBoxOk 4
      ⟨4193, 4201, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_203 :
    pcp022_evBoxOk 4
      ⟨4201, 4209, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_204 :
    pcp022_evBoxOk 4
      ⟨4209, 4217, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_205 :
    pcp022_evBoxOk 4
      ⟨4217, 4225, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_206 :
    pcp022_evBoxOk 4
      ⟨4225, 4233, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_207 :
    pcp022_evBoxOk 4
      ⟨4233, 4241, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_208 :
    pcp022_evBoxOk 4
      ⟨4241, 4249, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_209 :
    pcp022_evBoxOk 4
      ⟨4249, 4257, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_210 :
    pcp022_evBoxOk 4
      ⟨4257, 4265, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_211 :
    pcp022_evBoxOk 4
      ⟨4265, 4273, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_212 :
    pcp022_evBoxOk 4
      ⟨4273, 4281, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_213 :
    pcp022_evBoxOk 4
      ⟨4281, 4289, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_214 :
    pcp022_evBoxOk 4
      ⟨4289, 4297, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_215 :
    pcp022_evBoxOk 4
      ⟨4297, 4305, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_216 :
    pcp022_evBoxOk 4
      ⟨4305, 4313, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_217 :
    pcp022_evBoxOk 4
      ⟨4313, 4321, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_218 :
    pcp022_evBoxOk 4
      ⟨4321, 4329, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_219 :
    pcp022_evBoxOk 4
      ⟨4329, 4337, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_220 :
    pcp022_evBoxOk 4
      ⟨4337, 4345, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_221 :
    pcp022_evBoxOk 4
      ⟨4345, 4353, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_222 :
    pcp022_evBoxOk 4
      ⟨4353, 4361, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_223 :
    pcp022_evBoxOk 4
      ⟨4361, 4369, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_224 :
    pcp022_evBoxOk 4
      ⟨4369, 4377, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_225 :
    pcp022_evBoxOk 4
      ⟨4377, 4385, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_226 :
    pcp022_evBoxOk 4
      ⟨4385, 4393, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_227 :
    pcp022_evBoxOk 4
      ⟨4393, 4401, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_228 :
    pcp022_evBoxOk 4
      ⟨4401, 4409, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_229 :
    pcp022_evBoxOk 4
      ⟨4409, 4417, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_230 :
    pcp022_evBoxOk 4
      ⟨4417, 4425, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_231 :
    pcp022_evBoxOk 4
      ⟨4425, 4433, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_232 :
    pcp022_evBoxOk 4
      ⟨4433, 4441, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_233 :
    pcp022_evBoxOk 4
      ⟨4441, 4449, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_234 :
    pcp022_evBoxOk 4
      ⟨4449, 4457, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_235 :
    pcp022_evBoxOk 4
      ⟨4457, 4465, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_236 :
    pcp022_evBoxOk 4
      ⟨4465, 4473, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_237 :
    pcp022_evBoxOk 4
      ⟨4473, 4481, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_238 :
    pcp022_evBoxOk 4
      ⟨4481, 4489, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_239 :
    pcp022_evBoxOk 4
      ⟨4489, 4497, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_240 :
    pcp022_evBoxOk 4
      ⟨4497, 4505, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_241 :
    pcp022_evBoxOk 4
      ⟨4505, 4513, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_242 :
    pcp022_evBoxOk 4
      ⟨4513, 4521, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_243 :
    pcp022_evBoxOk 4
      ⟨4521, 4529, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_244 :
    pcp022_evBoxOk 4
      ⟨4529, 4537, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_245 :
    pcp022_evBoxOk 4
      ⟨4537, 4545, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_246 :
    pcp022_evBoxOk 4
      ⟨4545, 4553, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_247 :
    pcp022_evBoxOk 4
      ⟨4553, 4561, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_248 :
    pcp022_evBoxOk 4
      ⟨4561, 4569, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_249 :
    pcp022_evBoxOk 4
      ⟨4569, 4577, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_250 :
    pcp022_evBoxOk 4
      ⟨4577, 4585, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_251 :
    pcp022_evBoxOk 4
      ⟨4585, 4593, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_252 :
    pcp022_evBoxOk 4
      ⟨4593, 4601, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_253 :
    pcp022_evBoxOk 4
      ⟨4601, 4609, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_254 :
    pcp022_evBoxOk 4
      ⟨4609, 4617, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_255 :
    pcp022_evBoxOk 4
      ⟨4617, 4625, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_256 :
    pcp022_evBoxOk 4
      ⟨4625, 4633, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_257 :
    pcp022_evBoxOk 4
      ⟨4633, 4641, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_258 :
    pcp022_evBoxOk 4
      ⟨4641, 4649, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_259 :
    pcp022_evBoxOk 4
      ⟨4649, 4657, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_260 :
    pcp022_evBoxOk 4
      ⟨4657, 4665, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_261 :
    pcp022_evBoxOk 4
      ⟨4665, 4673, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_262 :
    pcp022_evBoxOk 4
      ⟨4673, 4681, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_263 :
    pcp022_evBoxOk 4
      ⟨4681, 4689, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_264 :
    pcp022_evBoxOk 4
      ⟨4689, 4697, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_265 :
    pcp022_evBoxOk 4
      ⟨4697, 4705, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_266 :
    pcp022_evBoxOk 4
      ⟨4705, 4713, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_267 :
    pcp022_evBoxOk 4
      ⟨4713, 4721, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_268 :
    pcp022_evBoxOk 4
      ⟨4721, 4729, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_269 :
    pcp022_evBoxOk 4
      ⟨4729, 4737, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_270 :
    pcp022_evBoxOk 4
      ⟨4737, 4745, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_271 :
    pcp022_evBoxOk 4
      ⟨4745, 4753, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_272 :
    pcp022_evBoxOk 4
      ⟨4753, 4761, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_273 :
    pcp022_evBoxOk 4
      ⟨4761, 4769, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_274 :
    pcp022_evBoxOk 4
      ⟨4769, 4777, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_275 :
    pcp022_evBoxOk 4
      ⟨4777, 4785, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_276 :
    pcp022_evBoxOk 4
      ⟨4785, 4793, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_277 :
    pcp022_evBoxOk 4
      ⟨4793, 4801, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_278 :
    pcp022_evBoxOk 4
      ⟨4801, 4809, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_279 :
    pcp022_evBoxOk 4
      ⟨4809, 4817, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_280 :
    pcp022_evBoxOk 4
      ⟨4817, 4825, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_281 :
    pcp022_evBoxOk 4
      ⟨4825, 4833, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_282 :
    pcp022_evBoxOk 4
      ⟨4833, 4841, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_283 :
    pcp022_evBoxOk 4
      ⟨4841, 4849, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_284 :
    pcp022_evBoxOk 4
      ⟨4849, 4857, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_285 :
    pcp022_evBoxOk 4
      ⟨4857, 4865, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_286 :
    pcp022_evBoxOk 4
      ⟨4865, 4873, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_287 :
    pcp022_evBoxOk 4
      ⟨4873, 4881, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_288 :
    pcp022_evBoxOk 4
      ⟨4881, 4889, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_289 :
    pcp022_evBoxOk 4
      ⟨4889, 4897, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_290 :
    pcp022_evBoxOk 4
      ⟨4897, 4905, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_291 :
    pcp022_evBoxOk 4
      ⟨4905, 4913, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_292 :
    pcp022_evBoxOk 4
      ⟨4913, 4921, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_293 :
    pcp022_evBoxOk 4
      ⟨4921, 4929, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_294 :
    pcp022_evBoxOk 4
      ⟨4929, 4937, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_295 :
    pcp022_evBoxOk 4
      ⟨4937, 4945, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_296 :
    pcp022_evBoxOk 4
      ⟨4945, 4949, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_297 :
    pcp022_evBoxOk 4
      ⟨4949, 4953, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_298 :
    pcp022_evBoxOk 4
      ⟨4953, 4957, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_299 :
    pcp022_evBoxOk 4
      ⟨4957, 4961, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_300 :
    pcp022_evBoxOk 4
      ⟨4961, 4965, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_301 :
    pcp022_evBoxOk 4
      ⟨4965, 4969, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_302 :
    pcp022_evBoxOk 4
      ⟨4969, 4973, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_303 :
    pcp022_evBoxOk 4
      ⟨4973, 4977, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_304 :
    pcp022_evBoxOk 4
      ⟨4977, 4981, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_305 :
    pcp022_evBoxOk 4
      ⟨4981, 4985, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_306 :
    pcp022_evBoxOk 4
      ⟨4985, 4989, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_307 :
    pcp022_evBoxOk 4
      ⟨4989, 4993, 512, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_308 :
    pcp022_evBoxOk 4
      ⟨4993, 4997, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_309 :
    pcp022_evBoxOk 4
      ⟨4997, 5001, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_310 :
    pcp022_evBoxOk 4
      ⟨5001, 5005, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_311 :
    pcp022_evBoxOk 4
      ⟨5005, 5009, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_312 :
    pcp022_evBoxOk 4
      ⟨5009, 5013, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_313 :
    pcp022_evBoxOk 4
      ⟨5013, 5017, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_314 :
    pcp022_evBoxOk 4
      ⟨5017, 5021, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_315 :
    pcp022_evBoxOk 4
      ⟨5021, 5025, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_316 :
    pcp022_evBoxOk 4
      ⟨5025, 5029, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_317 :
    pcp022_evBoxOk 4
      ⟨5029, 5033, 512, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_318 :
    pcp022_evBoxOk 4
      ⟨5033, 5037, 512, 20, 8, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_319 :
    pcp022_evBoxOk 4
      ⟨5037, 5041, 512, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_320 :
    pcp022_evBoxOk 4
      ⟨5041, 5045, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_321 :
    pcp022_evBoxOk 4
      ⟨5045, 5049, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_322 :
    pcp022_evBoxOk 4
      ⟨5049, 5053, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_323 :
    pcp022_evBoxOk 4
      ⟨5053, 5057, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_324 :
    pcp022_evBoxOk 4
      ⟨5057, 5061, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_325 :
    pcp022_evBoxOk 4
      ⟨5061, 5065, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_326 :
    pcp022_evBoxOk 4
      ⟨5065, 5069, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_327 :
    pcp022_evBoxOk 4
      ⟨5069, 5073, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_328 :
    pcp022_evBoxOk 4
      ⟨5073, 5077, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_329 :
    pcp022_evBoxOk 4
      ⟨5077, 5081, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_330 :
    pcp022_evBoxOk 4
      ⟨5081, 5085, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_331 :
    pcp022_evBoxOk 4
      ⟨5085, 5089, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_332 :
    pcp022_evBoxOk 4
      ⟨5089, 5093, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_333 :
    pcp022_evBoxOk 4
      ⟨5093, 5097, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_334 :
    pcp022_evBoxOk 4
      ⟨5097, 5101, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_335 :
    pcp022_evBoxOk 4
      ⟨5101, 5105, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_336 :
    pcp022_evBoxOk 4
      ⟨5105, 5109, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_337 :
    pcp022_evBoxOk 4
      ⟨5109, 5113, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_338 :
    pcp022_evBoxOk 4
      ⟨5113, 5117, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_339 :
    pcp022_evBoxOk 4
      ⟨5117, 5121, 512, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_340 :
    pcp022_evBoxOk 4
      ⟨5121, 5125, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_341 :
    pcp022_evBoxOk 4
      ⟨5125, 5129, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_342 :
    pcp022_evBoxOk 4
      ⟨5129, 5133, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_343 :
    pcp022_evBoxOk 4
      ⟨5133, 5137, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_344 :
    pcp022_evBoxOk 4
      ⟨5137, 5141, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_345 :
    pcp022_evBoxOk 4
      ⟨5141, 5145, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_346 :
    pcp022_evBoxOk 4
      ⟨5145, 5149, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_347 :
    pcp022_evBoxOk 4
      ⟨5149, 5153, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_348 :
    pcp022_evBoxOk 4
      ⟨5153, 5157, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_349 :
    pcp022_evBoxOk 4
      ⟨5157, 5161, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_350 :
    pcp022_evBoxOk 4
      ⟨5161, 5165, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_351 :
    pcp022_evBoxOk 4
      ⟨5165, 5169, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_352 :
    pcp022_evBoxOk 4
      ⟨5169, 5173, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_353 :
    pcp022_evBoxOk 4
      ⟨5173, 5177, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_354 :
    pcp022_evBoxOk 4
      ⟨5177, 5181, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_355 :
    pcp022_evBoxOk 4
      ⟨5181, 5185, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_356 :
    pcp022_evBoxOk 4
      ⟨5185, 5189, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_357 :
    pcp022_evBoxOk 4
      ⟨5189, 5193, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_358 :
    pcp022_evBoxOk 4
      ⟨5193, 5197, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_359 :
    pcp022_evBoxOk 4
      ⟨5197, 5201, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_360 :
    pcp022_evBoxOk 4
      ⟨5201, 5205, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_361 :
    pcp022_evBoxOk 4
      ⟨5205, 5209, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_362 :
    pcp022_evBoxOk 4
      ⟨5209, 5213, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_363 :
    pcp022_evBoxOk 4
      ⟨5213, 5217, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_364 :
    pcp022_evBoxOk 4
      ⟨5217, 5221, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_365 :
    pcp022_evBoxOk 4
      ⟨5221, 5225, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_366 :
    pcp022_evBoxOk 4
      ⟨5225, 5229, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_367 :
    pcp022_evBoxOk 4
      ⟨5229, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_368 :
    pcp022_evBoxOk 4
      ⟨5233, 5237, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_369 :
    pcp022_evBoxOk 4
      ⟨5237, 5241, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_370 :
    pcp022_evBoxOk 4
      ⟨5241, 5245, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_371 :
    pcp022_evBoxOk 4
      ⟨5245, 5249, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_372 :
    pcp022_evBoxOk 4
      ⟨5249, 5253, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_373 :
    pcp022_evBoxOk 4
      ⟨5253, 5261, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_374 :
    pcp022_evBoxOk 4
      ⟨5261, 5269, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_375 :
    pcp022_evBoxOk 4
      ⟨5269, 5277, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_376 :
    pcp022_evBoxOk 4
      ⟨5277, 5285, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_377 :
    pcp022_evBoxOk 4
      ⟨5285, 5293, 512, 19, 8, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_378 :
    pcp022_evBoxOk 4
      ⟨5293, 5301, 512, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_379 :
    pcp022_evBoxOk 4
      ⟨5301, 5309, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_380 :
    pcp022_evBoxOk 4
      ⟨5309, 5317, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_381 :
    pcp022_evBoxOk 4
      ⟨5317, 5325, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_382 :
    pcp022_evBoxOk 4
      ⟨5325, 5333, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_383 :
    pcp022_evBoxOk 4
      ⟨5333, 5341, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_384 :
    pcp022_evBoxOk 4
      ⟨5341, 5349, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_385 :
    pcp022_evBoxOk 4
      ⟨5349, 5357, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_386 :
    pcp022_evBoxOk 4
      ⟨5357, 5365, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_387 :
    pcp022_evBoxOk 4
      ⟨5365, 5373, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_388 :
    pcp022_evBoxOk 4
      ⟨5373, 5381, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_389 :
    pcp022_evBoxOk 4
      ⟨5381, 5389, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_390 :
    pcp022_evBoxOk 4
      ⟨5389, 5397, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_391 :
    pcp022_evBoxOk 4
      ⟨5397, 5405, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_392 :
    pcp022_evBoxOk 4
      ⟨5405, 5413, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_393 :
    pcp022_evBoxOk 4
      ⟨5413, 5421, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_394 :
    pcp022_evBoxOk 4
      ⟨5421, 5429, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_395 :
    pcp022_evBoxOk 4
      ⟨5429, 5437, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_396 :
    pcp022_evBoxOk 4
      ⟨5437, 5445, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_397 :
    pcp022_evBoxOk 4
      ⟨5445, 5453, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_398 :
    pcp022_evBoxOk 4
      ⟨5453, 5469, 512, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_399 :
    pcp022_evBoxOk 4
      ⟨5469, 5485, 512, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_400 :
    pcp022_evBoxOk 4
      ⟨5485, 5501, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_401 :
    pcp022_evBoxOk 4
      ⟨5501, 5517, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_402 :
    pcp022_evBoxOk 4
      ⟨5517, 5533, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_403 :
    pcp022_evBoxOk 4
      ⟨5533, 5549, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_404 :
    pcp022_evBoxOk 4
      ⟨5549, 5565, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_405 :
    pcp022_evBoxOk 4
      ⟨5565, 5581, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_406 :
    pcp022_evBoxOk 4
      ⟨5581, 5597, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_407 :
    pcp022_evBoxOk 4
      ⟨5597, 5613, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_408 :
    pcp022_evBoxOk 4
      ⟨5613, 5629, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_409 :
    pcp022_evBoxOk 4
      ⟨5629, 5645, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_410 :
    pcp022_evBoxOk 4
      ⟨5645, 5661, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_411 :
    pcp022_evBoxOk 4
      ⟨5661, 5677, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_412 :
    pcp022_evBoxOk 4
      ⟨5677, 5693, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_413 :
    pcp022_evBoxOk 4
      ⟨5693, 5709, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_414 :
    pcp022_evBoxOk 4
      ⟨5709, 5725, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_415 :
    pcp022_evBoxOk 4
      ⟨5725, 5741, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_416 :
    pcp022_evBoxOk 4
      ⟨5741, 5757, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_417 :
    pcp022_evBoxOk 4
      ⟨5757, 5773, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_418 :
    pcp022_evBoxOk 4
      ⟨5773, 5789, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_419 :
    pcp022_evBoxOk 4
      ⟨5789, 5805, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_420 :
    pcp022_evBoxOk 4
      ⟨5805, 5821, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_421 :
    pcp022_evBoxOk 4
      ⟨5821, 5837, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_422 :
    pcp022_evBoxOk 4
      ⟨5837, 5853, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_423 :
    pcp022_evBoxOk 4
      ⟨5853, 5885, 512, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_424 :
    pcp022_evBoxOk 4
      ⟨5885, 5917, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_425 :
    pcp022_evBoxOk 4
      ⟨5917, 5949, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_426 :
    pcp022_evBoxOk 4
      ⟨5949, 5981, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_427 :
    pcp022_evBoxOk 4
      ⟨5981, 6013, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_428 :
    pcp022_evBoxOk 4
      ⟨6013, 6045, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_429 :
    pcp022_evBoxOk 4
      ⟨6045, 6077, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_430 :
    pcp022_evBoxOk 4
      ⟨6077, 6109, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_431 :
    pcp022_evBoxOk 4
      ⟨6109, 6141, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_432 :
    pcp022_evBoxOk 4
      ⟨6141, 6173, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_433 :
    pcp022_evBoxOk 4
      ⟨6173, 6205, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_434 :
    pcp022_evBoxOk 4
      ⟨6205, 6237, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_435 :
    pcp022_evBoxOk 4
      ⟨6237, 6269, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_436 :
    pcp022_evBoxOk 4
      ⟨6269, 6301, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_437 :
    pcp022_evBoxOk 4
      ⟨6301, 6333, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_438 :
    pcp022_evBoxOk 4
      ⟨6333, 6365, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_439 :
    pcp022_evBoxOk 4
      ⟨6365, 6397, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_440 :
    pcp022_evBoxOk 4
      ⟨6397, 6429, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_441 :
    pcp022_evBoxOk 4
      ⟨6429, 6461, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_442 :
    pcp022_evBoxOk 4
      ⟨6461, 6493, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_443 :
    pcp022_evBoxOk 4
      ⟨6493, 6525, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_444 :
    pcp022_evBoxOk 4
      ⟨6525, 6557, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_445 :
    pcp022_evBoxOk 4
      ⟨6557, 6589, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_446 :
    pcp022_evBoxOk 4
      ⟨6589, 6653, 512, 18, 6, 2⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_447 :
    pcp022_evBoxOk 4
      ⟨6653, 6717, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_448 :
    pcp022_evBoxOk 4
      ⟨6717, 6781, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_449 :
    pcp022_evBoxOk 4
      ⟨6781, 6845, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_450 :
    pcp022_evBoxOk 4
      ⟨6845, 6909, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_451 :
    pcp022_evBoxOk 4
      ⟨6909, 6973, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_452 :
    pcp022_evBoxOk 4
      ⟨6973, 7037, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_453 :
    pcp022_evBoxOk 4
      ⟨7037, 7101, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_454 :
    pcp022_evBoxOk 4
      ⟨7101, 7165, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_455 :
    pcp022_evBoxOk 4
      ⟨7165, 7229, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_456 :
    pcp022_evBoxOk 4
      ⟨7229, 7293, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_457 :
    pcp022_evBoxOk 4
      ⟨7293, 7357, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_458 :
    pcp022_evBoxOk 4
      ⟨7357, 7421, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_459 :
    pcp022_evBoxOk 4
      ⟨7421, 7485, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_460 :
    pcp022_evBoxOk 4
      ⟨7485, 7549, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_461 :
    pcp022_evBoxOk 4
      ⟨7549, 7613, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_462 :
    pcp022_evBoxOk 4
      ⟨7613, 7677, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_463 :
    pcp022_evBoxOk 4
      ⟨7677, 7741, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_464 :
    pcp022_evBoxOk 4
      ⟨7741, 7805, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_465 :
    pcp022_evBoxOk 4
      ⟨7805, 7869, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_466 :
    pcp022_evBoxOk 4
      ⟨7869, 7933, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_467 :
    pcp022_evBoxOk 4
      ⟨7933, 7997, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_468 :
    pcp022_evBoxOk 4
      ⟨7997, 8125, 512, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_469 :
    pcp022_evBoxOk 4
      ⟨8125, 8253, 512, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_470 :
    pcp022_evBoxOk 4
      ⟨8253, 8381, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_471 :
    pcp022_evBoxOk 4
      ⟨8381, 8509, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_472 :
    pcp022_evBoxOk 4
      ⟨8509, 8637, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_473 :
    pcp022_evBoxOk 4
      ⟨8637, 8765, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_474 :
    pcp022_evBoxOk 4
      ⟨8765, 8893, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_475 :
    pcp022_evBoxOk 4
      ⟨8893, 9021, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_476 :
    pcp022_evBoxOk 4
      ⟨9021, 9149, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_477 :
    pcp022_evBoxOk 4
      ⟨9149, 9277, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_478 :
    pcp022_evBoxOk 4
      ⟨9277, 9405, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_479 :
    pcp022_evBoxOk 4
      ⟨9405, 9533, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_480 :
    pcp022_evBoxOk 4
      ⟨9533, 9661, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_481 :
    pcp022_evBoxOk 4
      ⟨9661, 9789, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_482 :
    pcp022_evBoxOk 4
      ⟨9789, 9917, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_483 :
    pcp022_evBoxOk 4
      ⟨9917, 10045, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_484 :
    pcp022_evBoxOk 4
      ⟨10045, 10173, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_485 :
    pcp022_evBoxOk 4
      ⟨10173, 10301, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_486 :
    pcp022_evBoxOk 4
      ⟨10301, 10429, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_487 :
    pcp022_evBoxOk 4
      ⟨10429, 10557, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_488 :
    pcp022_evBoxOk 4
      ⟨10557, 10685, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_489 :
    pcp022_evBoxOk 4
      ⟨10685, 10813, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_490 :
    pcp022_evBoxOk 4
      ⟨10813, 11069, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_491 :
    pcp022_evBoxOk 4
      ⟨11069, 11325, 512, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_492 :
    pcp022_evBoxOk 4
      ⟨11325, 11581, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_493 :
    pcp022_evBoxOk 4
      ⟨11581, 11837, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_494 :
    pcp022_evBoxOk 4
      ⟨11837, 12093, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_495 :
    pcp022_evBoxOk 4
      ⟨12093, 12349, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_496 :
    pcp022_evBoxOk 4
      ⟨12349, 12605, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_497 :
    pcp022_evBoxOk 4
      ⟨12605, 12861, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_498 :
    pcp022_evBoxOk 4
      ⟨12861, 13117, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_499 :
    pcp022_evBoxOk 4
      ⟨13117, 13373, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_500 :
    pcp022_evBoxOk 4
      ⟨13373, 13629, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_501 :
    pcp022_evBoxOk 4
      ⟨13629, 13885, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_502 :
    pcp022_evBoxOk 4
      ⟨13885, 14141, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_503 :
    pcp022_evBoxOk 4
      ⟨14141, 14397, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_504 :
    pcp022_evBoxOk 4
      ⟨14397, 14653, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_505 :
    pcp022_evBoxOk 4
      ⟨14653, 14909, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_506 :
    pcp022_evBoxOk 4
      ⟨14909, 15165, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_507 :
    pcp022_evBoxOk 4
      ⟨15165, 15421, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_508 :
    pcp022_evBoxOk 4
      ⟨15421, 15677, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_509 :
    pcp022_evBoxOk 4
      ⟨15677, 15933, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_510 :
    pcp022_evBoxOk 4
      ⟨15933, 16189, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_511 :
    pcp022_evBoxOk 4
      ⟨16189, 16701, 512, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_512 :
    pcp022_evBoxOk 4
      ⟨16701, 17213, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_513 :
    pcp022_evBoxOk 4
      ⟨17213, 17725, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_514 :
    pcp022_evBoxOk 4
      ⟨17725, 18237, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_515 :
    pcp022_evBoxOk 4
      ⟨18237, 18749, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_516 :
    pcp022_evBoxOk 4
      ⟨18749, 19261, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_517 :
    pcp022_evBoxOk 4
      ⟨19261, 19773, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_518 :
    pcp022_evBoxOk 4
      ⟨19773, 20285, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_519 :
    pcp022_evBoxOk 4
      ⟨20285, 20797, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_520 :
    pcp022_evBoxOk 4
      ⟨20797, 21309, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_521 :
    pcp022_evBoxOk 4
      ⟨21309, 21821, 512, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_522 :
    pcp022_evBoxOk 4
      ⟨21821, 22333, 512, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_523 :
    pcp022_evBoxOk 4
      ⟨22333, 22845, 512, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_524 :
    pcp022_evBoxOk 4
      ⟨22845, 23357, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_525 :
    pcp022_evBoxOk 4
      ⟨23357, 23869, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp022_ev4_s1_526 :
    pcp022_evBoxOk 4
      ⟨23869, 24576, 512, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp022_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨2749, 2751, 512, 26, 8, 2⟩, ⟨2751, 2753, 512, 26, 7, 2⟩, ⟨2753, 2757, 512, 22, 8, 2⟩,
   ⟨2757, 2761, 512, 22, 7, 2⟩, ⟨2761, 2765, 512, 22, 7, 1⟩, ⟨2765, 2769, 512, 22, 7, 1⟩,
   ⟨2769, 2773, 512, 22, 7, 1⟩, ⟨2773, 2781, 512, 22, 7, 2⟩, ⟨2781, 2789, 512, 22, 7, 1⟩,
   ⟨2789, 2797, 512, 22, 7, 1⟩, ⟨2797, 2805, 512, 22, 6, 1⟩, ⟨2805, 2813, 512, 22, 6, 1⟩,
   ⟨2813, 2821, 512, 22, 6, 1⟩, ⟨2821, 2829, 512, 22, 6, 1⟩, ⟨2829, 2837, 512, 22, 6, 1⟩,
   ⟨2837, 2845, 512, 22, 6, 1⟩, ⟨2845, 2853, 512, 22, 6, 1⟩, ⟨2853, 2869, 512, 22, 7, 2⟩,
   ⟨2869, 2885, 512, 22, 6, 1⟩, ⟨2885, 2901, 512, 22, 6, 1⟩, ⟨2901, 2917, 512, 22, 6, 1⟩,
   ⟨2917, 2933, 512, 22, 6, 1⟩, ⟨2933, 2949, 512, 22, 6, 1⟩, ⟨2949, 2965, 512, 22, 6, 1⟩,
   ⟨2965, 2981, 512, 22, 6, 1⟩, ⟨2981, 2997, 512, 22, 5, 1⟩, ⟨2997, 3013, 512, 22, 5, 1⟩,
   ⟨3013, 3029, 512, 22, 5, 1⟩, ⟨3029, 3045, 512, 22, 5, 1⟩, ⟨3045, 3061, 512, 22, 5, 1⟩,
   ⟨3061, 3077, 512, 22, 5, 1⟩, ⟨3077, 3093, 512, 21, 5, 1⟩, ⟨3093, 3109, 512, 21, 5, 1⟩,
   ⟨3109, 3125, 512, 21, 5, 1⟩, ⟨3125, 3141, 512, 21, 6, 1⟩, ⟨3141, 3157, 512, 21, 6, 1⟩,
   ⟨3157, 3173, 512, 21, 6, 1⟩, ⟨3173, 3189, 512, 21, 6, 1⟩, ⟨3189, 3205, 512, 21, 6, 1⟩,
   ⟨3205, 3221, 512, 21, 6, 1⟩, ⟨3221, 3237, 512, 21, 6, 1⟩, ⟨3237, 3253, 512, 21, 6, 1⟩,
   ⟨3253, 3269, 512, 21, 6, 1⟩, ⟨3269, 3285, 512, 21, 6, 1⟩, ⟨3285, 3301, 512, 21, 7, 1⟩,
   ⟨3301, 3317, 512, 21, 7, 2⟩, ⟨3317, 3325, 512, 21, 6, 1⟩, ⟨3325, 3333, 512, 21, 6, 1⟩,
   ⟨3333, 3341, 512, 21, 6, 1⟩, ⟨3341, 3349, 512, 21, 6, 1⟩, ⟨3349, 3357, 512, 21, 6, 1⟩,
   ⟨3357, 3365, 512, 21, 6, 1⟩, ⟨3365, 3373, 512, 21, 6, 1⟩, ⟨3373, 3381, 512, 21, 6, 1⟩,
   ⟨3381, 3389, 512, 21, 6, 1⟩, ⟨3389, 3397, 512, 21, 6, 1⟩, ⟨3397, 3405, 512, 21, 6, 1⟩,
   ⟨3405, 3413, 512, 21, 6, 1⟩, ⟨3413, 3421, 512, 21, 6, 1⟩, ⟨3421, 3429, 512, 21, 6, 1⟩]
def pcp022_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨3429, 3437, 512, 21, 6, 1⟩, ⟨3437, 3445, 512, 21, 7, 1⟩, ⟨3445, 3453, 512, 21, 7, 1⟩,
   ⟨3453, 3461, 512, 21, 7, 1⟩, ⟨3461, 3469, 512, 21, 7, 1⟩, ⟨3469, 3477, 512, 21, 7, 2⟩,
   ⟨3477, 3485, 512, 21, 7, 2⟩, ⟨3485, 3493, 512, 21, 7, 2⟩, ⟨3493, 3501, 512, 21, 8, 2⟩,
   ⟨3501, 3505, 512, 21, 7, 1⟩, ⟨3505, 3509, 512, 21, 7, 1⟩, ⟨3509, 3513, 512, 21, 7, 1⟩,
   ⟨3513, 3517, 512, 21, 7, 1⟩, ⟨3517, 3521, 512, 21, 7, 1⟩, ⟨3521, 3525, 512, 21, 7, 1⟩,
   ⟨3525, 3529, 512, 21, 7, 1⟩, ⟨3529, 3533, 512, 21, 7, 1⟩, ⟨3533, 3537, 512, 21, 7, 1⟩,
   ⟨3537, 3541, 512, 21, 7, 1⟩, ⟨3541, 3545, 512, 21, 8, 1⟩, ⟨3545, 3549, 512, 21, 7, 2⟩,
   ⟨3549, 3553, 512, 21, 7, 2⟩, ⟨3553, 3557, 512, 21, 7, 2⟩, ⟨3557, 3561, 512, 21, 7, 2⟩,
   ⟨3561, 3565, 512, 21, 7, 2⟩, ⟨3565, 3569, 512, 21, 7, 2⟩, ⟨3569, 3573, 512, 21, 7, 2⟩,
   ⟨3573, 3577, 512, 21, 7, 2⟩, ⟨3577, 3581, 512, 21, 7, 2⟩, ⟨3581, 3585, 512, 21, 7, 2⟩,
   ⟨3585, 3589, 512, 21, 7, 2⟩, ⟨3589, 3593, 512, 21, 8, 2⟩, ⟨3593, 3597, 512, 21, 8, 2⟩,
   ⟨3597, 3601, 512, 21, 8, 2⟩, ⟨3601, 3605, 512, 21, 8, 2⟩, ⟨3605, 3609, 512, 21, 8, 2⟩,
   ⟨3609, 3613, 512, 21, 8, 2⟩, ⟨3613, 3617, 512, 21, 8, 2⟩, ⟨3617, 3621, 512, 21, 8, 2⟩,
   ⟨3621, 3625, 512, 21, 8, 2⟩, ⟨3625, 3629, 512, 21, 8, 2⟩, ⟨3629, 3633, 512, 21, 8, 2⟩,
   ⟨3633, 3637, 512, 21, 8, 2⟩, ⟨3637, 3641, 512, 21, 8, 2⟩, ⟨3641, 3645, 512, 21, 8, 2⟩,
   ⟨3645, 3649, 512, 21, 8, 2⟩, ⟨3649, 3653, 512, 21, 8, 2⟩, ⟨3653, 3657, 512, 21, 8, 2⟩,
   ⟨3657, 3661, 512, 21, 7, 2⟩, ⟨3661, 3665, 512, 21, 7, 2⟩, ⟨3665, 3669, 512, 21, 7, 2⟩,
   ⟨3669, 3673, 512, 21, 7, 2⟩, ⟨3673, 3677, 512, 21, 7, 2⟩, ⟨3677, 3681, 512, 21, 7, 2⟩,
   ⟨3681, 3685, 512, 21, 7, 2⟩, ⟨3685, 3689, 512, 21, 7, 2⟩, ⟨3689, 3693, 512, 21, 7, 2⟩,
   ⟨3693, 3697, 512, 21, 7, 2⟩, ⟨3697, 3701, 512, 21, 7, 2⟩, ⟨3701, 3705, 512, 21, 7, 2⟩]
def pcp022_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨3705, 3709, 512, 21, 7, 2⟩, ⟨3709, 3713, 512, 21, 7, 2⟩, ⟨3713, 3717, 512, 21, 7, 2⟩,
   ⟨3717, 3721, 512, 21, 7, 2⟩, ⟨3721, 3725, 512, 21, 7, 2⟩, ⟨3725, 3729, 512, 21, 7, 2⟩,
   ⟨3729, 3733, 512, 21, 7, 2⟩, ⟨3733, 3737, 512, 21, 7, 2⟩, ⟨3737, 3741, 512, 21, 7, 2⟩,
   ⟨3741, 3745, 512, 21, 8, 1⟩, ⟨3745, 3749, 512, 21, 7, 1⟩, ⟨3749, 3753, 512, 21, 7, 1⟩,
   ⟨3753, 3757, 512, 21, 7, 1⟩, ⟨3757, 3761, 512, 21, 7, 1⟩, ⟨3761, 3765, 512, 21, 7, 1⟩,
   ⟨3765, 3769, 512, 21, 7, 1⟩, ⟨3769, 3773, 512, 21, 7, 1⟩, ⟨3773, 3777, 512, 21, 7, 1⟩,
   ⟨3777, 3781, 512, 21, 7, 1⟩, ⟨3781, 3785, 512, 21, 7, 1⟩, ⟨3785, 3789, 512, 21, 7, 1⟩,
   ⟨3789, 3793, 512, 21, 7, 1⟩, ⟨3793, 3797, 512, 21, 7, 1⟩, ⟨3797, 3801, 512, 21, 7, 1⟩,
   ⟨3801, 3805, 512, 21, 7, 1⟩, ⟨3805, 3809, 512, 21, 7, 1⟩, ⟨3809, 3813, 512, 21, 7, 1⟩,
   ⟨3813, 3817, 512, 21, 7, 1⟩, ⟨3817, 3821, 512, 21, 7, 1⟩, ⟨3821, 3825, 512, 21, 7, 1⟩,
   ⟨3825, 3829, 512, 21, 7, 1⟩, ⟨3829, 3833, 512, 21, 7, 1⟩, ⟨3833, 3837, 512, 21, 7, 1⟩,
   ⟨3837, 3841, 512, 21, 7, 1⟩, ⟨3841, 3845, 512, 21, 7, 1⟩, ⟨3845, 3849, 512, 21, 7, 1⟩,
   ⟨3849, 3853, 512, 21, 7, 1⟩, ⟨3853, 3857, 512, 21, 7, 1⟩, ⟨3857, 3861, 512, 21, 6, 1⟩,
   ⟨3861, 3865, 512, 21, 6, 1⟩, ⟨3865, 3869, 512, 21, 6, 1⟩, ⟨3869, 3873, 512, 21, 6, 1⟩,
   ⟨3873, 3881, 512, 21, 8, 2⟩, ⟨3881, 3889, 512, 21, 7, 2⟩, ⟨3889, 3897, 512, 21, 7, 2⟩,
   ⟨3897, 3905, 512, 21, 7, 2⟩, ⟨3905, 3913, 512, 21, 7, 2⟩, ⟨3913, 3921, 512, 21, 7, 2⟩,
   ⟨3921, 3929, 512, 21, 7, 2⟩, ⟨3929, 3937, 512, 21, 7, 2⟩, ⟨3937, 3945, 512, 21, 7, 2⟩,
   ⟨3945, 3953, 512, 21, 7, 2⟩, ⟨3953, 3961, 512, 21, 7, 2⟩, ⟨3961, 3969, 512, 21, 7, 2⟩,
   ⟨3969, 3977, 512, 21, 7, 2⟩, ⟨3977, 3985, 512, 21, 7, 2⟩, ⟨3985, 3993, 512, 21, 7, 2⟩,
   ⟨3993, 4001, 512, 21, 7, 2⟩, ⟨4001, 4009, 512, 21, 7, 2⟩, ⟨4009, 4017, 512, 21, 7, 2⟩]
def pcp022_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨4017, 4025, 512, 21, 7, 2⟩, ⟨4025, 4033, 512, 21, 7, 2⟩, ⟨4033, 4041, 512, 21, 6, 2⟩,
   ⟨4041, 4049, 512, 21, 6, 2⟩, ⟨4049, 4057, 512, 21, 6, 2⟩, ⟨4057, 4065, 512, 21, 8, 1⟩,
   ⟨4065, 4073, 512, 21, 7, 1⟩, ⟨4073, 4081, 512, 21, 7, 1⟩, ⟨4081, 4089, 512, 21, 7, 1⟩,
   ⟨4089, 4097, 512, 21, 7, 1⟩, ⟨4097, 4105, 512, 20, 7, 1⟩, ⟨4105, 4113, 512, 20, 7, 1⟩,
   ⟨4113, 4121, 512, 20, 7, 1⟩, ⟨4121, 4129, 512, 20, 7, 1⟩, ⟨4129, 4137, 512, 20, 7, 1⟩,
   ⟨4137, 4145, 512, 20, 7, 1⟩, ⟨4145, 4153, 512, 20, 7, 1⟩, ⟨4153, 4161, 512, 20, 7, 1⟩,
   ⟨4161, 4169, 512, 20, 7, 1⟩, ⟨4169, 4177, 512, 20, 6, 1⟩, ⟨4177, 4185, 512, 20, 6, 1⟩,
   ⟨4185, 4193, 512, 20, 6, 1⟩, ⟨4193, 4201, 512, 20, 6, 1⟩, ⟨4201, 4209, 512, 20, 6, 1⟩,
   ⟨4209, 4217, 512, 20, 6, 1⟩, ⟨4217, 4225, 512, 20, 6, 1⟩, ⟨4225, 4233, 512, 20, 6, 1⟩,
   ⟨4233, 4241, 512, 20, 6, 1⟩, ⟨4241, 4249, 512, 20, 6, 1⟩, ⟨4249, 4257, 512, 20, 6, 1⟩,
   ⟨4257, 4265, 512, 20, 6, 1⟩, ⟨4265, 4273, 512, 20, 6, 1⟩, ⟨4273, 4281, 512, 20, 6, 1⟩,
   ⟨4281, 4289, 512, 20, 6, 1⟩, ⟨4289, 4297, 512, 20, 6, 1⟩, ⟨4297, 4305, 512, 20, 6, 1⟩,
   ⟨4305, 4313, 512, 20, 6, 1⟩, ⟨4313, 4321, 512, 20, 6, 1⟩, ⟨4321, 4329, 512, 20, 6, 1⟩,
   ⟨4329, 4337, 512, 20, 6, 1⟩, ⟨4337, 4345, 512, 20, 6, 1⟩, ⟨4345, 4353, 512, 20, 6, 1⟩,
   ⟨4353, 4361, 512, 20, 6, 1⟩, ⟨4361, 4369, 512, 20, 6, 1⟩, ⟨4369, 4377, 512, 20, 6, 1⟩,
   ⟨4377, 4385, 512, 20, 6, 1⟩, ⟨4385, 4393, 512, 20, 6, 1⟩, ⟨4393, 4401, 512, 20, 6, 1⟩,
   ⟨4401, 4409, 512, 20, 6, 1⟩, ⟨4409, 4417, 512, 20, 6, 1⟩, ⟨4417, 4425, 512, 20, 6, 1⟩,
   ⟨4425, 4433, 512, 20, 6, 1⟩, ⟨4433, 4441, 512, 20, 6, 1⟩, ⟨4441, 4449, 512, 20, 6, 1⟩,
   ⟨4449, 4457, 512, 20, 6, 1⟩, ⟨4457, 4465, 512, 20, 6, 1⟩, ⟨4465, 4473, 512, 20, 6, 1⟩,
   ⟨4473, 4481, 512, 20, 6, 1⟩, ⟨4481, 4489, 512, 20, 6, 1⟩, ⟨4489, 4497, 512, 20, 6, 1⟩]
def pcp022_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨4497, 4505, 512, 20, 6, 1⟩, ⟨4505, 4513, 512, 20, 6, 1⟩, ⟨4513, 4521, 512, 20, 6, 1⟩,
   ⟨4521, 4529, 512, 20, 6, 1⟩, ⟨4529, 4537, 512, 20, 6, 1⟩, ⟨4537, 4545, 512, 20, 6, 1⟩,
   ⟨4545, 4553, 512, 20, 6, 1⟩, ⟨4553, 4561, 512, 20, 6, 1⟩, ⟨4561, 4569, 512, 20, 6, 1⟩,
   ⟨4569, 4577, 512, 20, 6, 1⟩, ⟨4577, 4585, 512, 20, 6, 1⟩, ⟨4585, 4593, 512, 20, 6, 1⟩,
   ⟨4593, 4601, 512, 20, 6, 1⟩, ⟨4601, 4609, 512, 20, 6, 1⟩, ⟨4609, 4617, 512, 20, 6, 1⟩,
   ⟨4617, 4625, 512, 20, 6, 1⟩, ⟨4625, 4633, 512, 20, 6, 1⟩, ⟨4633, 4641, 512, 20, 6, 1⟩,
   ⟨4641, 4649, 512, 20, 6, 1⟩, ⟨4649, 4657, 512, 20, 6, 1⟩, ⟨4657, 4665, 512, 20, 6, 1⟩,
   ⟨4665, 4673, 512, 20, 6, 1⟩, ⟨4673, 4681, 512, 20, 6, 1⟩, ⟨4681, 4689, 512, 20, 6, 1⟩,
   ⟨4689, 4697, 512, 20, 6, 1⟩, ⟨4697, 4705, 512, 20, 6, 1⟩, ⟨4705, 4713, 512, 20, 6, 1⟩,
   ⟨4713, 4721, 512, 20, 6, 1⟩, ⟨4721, 4729, 512, 20, 6, 1⟩, ⟨4729, 4737, 512, 20, 6, 1⟩,
   ⟨4737, 4745, 512, 20, 6, 1⟩, ⟨4745, 4753, 512, 20, 6, 1⟩, ⟨4753, 4761, 512, 20, 6, 1⟩,
   ⟨4761, 4769, 512, 20, 6, 1⟩, ⟨4769, 4777, 512, 20, 6, 1⟩, ⟨4777, 4785, 512, 20, 6, 1⟩,
   ⟨4785, 4793, 512, 20, 6, 1⟩, ⟨4793, 4801, 512, 20, 6, 1⟩, ⟨4801, 4809, 512, 20, 6, 1⟩,
   ⟨4809, 4817, 512, 20, 6, 1⟩, ⟨4817, 4825, 512, 20, 6, 1⟩, ⟨4825, 4833, 512, 20, 7, 1⟩,
   ⟨4833, 4841, 512, 20, 7, 1⟩, ⟨4841, 4849, 512, 20, 7, 1⟩, ⟨4849, 4857, 512, 20, 7, 1⟩,
   ⟨4857, 4865, 512, 20, 7, 1⟩, ⟨4865, 4873, 512, 20, 7, 1⟩, ⟨4873, 4881, 512, 20, 6, 2⟩,
   ⟨4881, 4889, 512, 20, 6, 2⟩, ⟨4889, 4897, 512, 20, 6, 2⟩, ⟨4897, 4905, 512, 20, 7, 2⟩,
   ⟨4905, 4913, 512, 20, 7, 2⟩, ⟨4913, 4921, 512, 20, 7, 2⟩, ⟨4921, 4929, 512, 20, 7, 2⟩,
   ⟨4929, 4937, 512, 20, 7, 2⟩, ⟨4937, 4945, 512, 20, 7, 2⟩, ⟨4945, 4949, 512, 20, 6, 1⟩,
   ⟨4949, 4953, 512, 20, 6, 1⟩, ⟨4953, 4957, 512, 20, 6, 1⟩, ⟨4957, 4961, 512, 20, 6, 1⟩]
def pcp022_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨4961, 4965, 512, 20, 6, 1⟩, ⟨4965, 4969, 512, 20, 6, 1⟩, ⟨4969, 4973, 512, 20, 6, 1⟩,
   ⟨4973, 4977, 512, 20, 6, 1⟩, ⟨4977, 4981, 512, 20, 6, 1⟩, ⟨4981, 4985, 512, 20, 6, 1⟩,
   ⟨4985, 4989, 512, 20, 6, 1⟩, ⟨4989, 4993, 512, 20, 6, 1⟩, ⟨4993, 4997, 512, 20, 7, 1⟩,
   ⟨4997, 5001, 512, 20, 7, 1⟩, ⟨5001, 5005, 512, 20, 7, 1⟩, ⟨5005, 5009, 512, 20, 7, 1⟩,
   ⟨5009, 5013, 512, 20, 7, 1⟩, ⟨5013, 5017, 512, 20, 7, 1⟩, ⟨5017, 5021, 512, 20, 7, 1⟩,
   ⟨5021, 5025, 512, 20, 7, 1⟩, ⟨5025, 5029, 512, 20, 7, 1⟩, ⟨5029, 5033, 512, 20, 7, 1⟩,
   ⟨5033, 5037, 512, 20, 8, 1⟩, ⟨5037, 5041, 512, 20, 6, 2⟩, ⟨5041, 5045, 512, 20, 7, 2⟩,
   ⟨5045, 5049, 512, 20, 7, 2⟩, ⟨5049, 5053, 512, 20, 7, 2⟩, ⟨5053, 5057, 512, 20, 7, 2⟩,
   ⟨5057, 5061, 512, 20, 7, 2⟩, ⟨5061, 5065, 512, 20, 7, 2⟩, ⟨5065, 5069, 512, 20, 7, 2⟩,
   ⟨5069, 5073, 512, 20, 7, 2⟩, ⟨5073, 5077, 512, 20, 7, 2⟩, ⟨5077, 5081, 512, 20, 7, 2⟩,
   ⟨5081, 5085, 512, 20, 7, 2⟩, ⟨5085, 5089, 512, 20, 7, 2⟩, ⟨5089, 5093, 512, 20, 7, 2⟩,
   ⟨5093, 5097, 512, 20, 7, 2⟩, ⟨5097, 5101, 512, 20, 7, 2⟩, ⟨5101, 5105, 512, 20, 7, 2⟩,
   ⟨5105, 5109, 512, 20, 7, 2⟩, ⟨5109, 5113, 512, 20, 7, 2⟩, ⟨5113, 5117, 512, 20, 7, 2⟩,
   ⟨5117, 5121, 512, 20, 7, 2⟩, ⟨5121, 5125, 512, 19, 7, 2⟩, ⟨5125, 5129, 512, 19, 7, 2⟩,
   ⟨5129, 5133, 512, 19, 7, 2⟩, ⟨5133, 5137, 512, 19, 7, 2⟩, ⟨5137, 5141, 512, 19, 7, 2⟩,
   ⟨5141, 5145, 512, 19, 7, 2⟩, ⟨5145, 5149, 512, 19, 7, 2⟩, ⟨5149, 5153, 512, 19, 7, 2⟩,
   ⟨5153, 5157, 512, 19, 7, 2⟩, ⟨5157, 5161, 512, 19, 7, 2⟩, ⟨5161, 5165, 512, 19, 7, 2⟩,
   ⟨5165, 5169, 512, 19, 7, 2⟩, ⟨5169, 5173, 512, 19, 7, 2⟩, ⟨5173, 5177, 512, 19, 7, 2⟩,
   ⟨5177, 5181, 512, 19, 7, 2⟩, ⟨5181, 5185, 512, 19, 7, 2⟩, ⟨5185, 5189, 512, 19, 7, 2⟩,
   ⟨5189, 5193, 512, 19, 6, 2⟩, ⟨5193, 5197, 512, 19, 6, 2⟩, ⟨5197, 5201, 512, 19, 6, 2⟩]
def pcp022_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨5201, 5205, 512, 19, 7, 1⟩, ⟨5205, 5209, 512, 19, 7, 1⟩, ⟨5209, 5213, 512, 19, 7, 1⟩,
   ⟨5213, 5217, 512, 19, 7, 1⟩, ⟨5217, 5221, 512, 19, 7, 1⟩, ⟨5221, 5225, 512, 19, 7, 1⟩,
   ⟨5225, 5229, 512, 19, 6, 1⟩, ⟨5229, 5233, 512, 19, 6, 1⟩, ⟨5233, 5237, 512, 19, 6, 1⟩,
   ⟨5237, 5241, 512, 19, 6, 1⟩, ⟨5241, 5245, 512, 19, 6, 1⟩, ⟨5245, 5249, 512, 19, 6, 1⟩,
   ⟨5249, 5253, 512, 19, 6, 1⟩, ⟨5253, 5261, 512, 19, 7, 2⟩, ⟨5261, 5269, 512, 19, 7, 2⟩,
   ⟨5269, 5277, 512, 19, 6, 2⟩, ⟨5277, 5285, 512, 19, 6, 2⟩, ⟨5285, 5293, 512, 19, 8, 1⟩,
   ⟨5293, 5301, 512, 19, 7, 1⟩, ⟨5301, 5309, 512, 19, 6, 1⟩, ⟨5309, 5317, 512, 19, 6, 1⟩,
   ⟨5317, 5325, 512, 19, 6, 1⟩, ⟨5325, 5333, 512, 19, 6, 1⟩, ⟨5333, 5341, 512, 19, 6, 1⟩,
   ⟨5341, 5349, 512, 19, 6, 1⟩, ⟨5349, 5357, 512, 19, 6, 1⟩, ⟨5357, 5365, 512, 19, 6, 1⟩,
   ⟨5365, 5373, 512, 19, 6, 1⟩, ⟨5373, 5381, 512, 19, 6, 1⟩, ⟨5381, 5389, 512, 19, 6, 1⟩,
   ⟨5389, 5397, 512, 19, 6, 1⟩, ⟨5397, 5405, 512, 19, 6, 1⟩, ⟨5405, 5413, 512, 19, 5, 1⟩,
   ⟨5413, 5421, 512, 19, 5, 1⟩, ⟨5421, 5429, 512, 19, 5, 1⟩, ⟨5429, 5437, 512, 19, 5, 1⟩,
   ⟨5437, 5445, 512, 19, 5, 1⟩, ⟨5445, 5453, 512, 19, 5, 1⟩, ⟨5453, 5469, 512, 19, 7, 2⟩,
   ⟨5469, 5485, 512, 19, 6, 2⟩, ⟨5485, 5501, 512, 19, 6, 1⟩, ⟨5501, 5517, 512, 19, 6, 1⟩,
   ⟨5517, 5533, 512, 19, 6, 1⟩, ⟨5533, 5549, 512, 19, 5, 1⟩, ⟨5549, 5565, 512, 19, 5, 1⟩,
   ⟨5565, 5581, 512, 19, 5, 1⟩, ⟨5581, 5597, 512, 19, 5, 1⟩, ⟨5597, 5613, 512, 19, 5, 1⟩,
   ⟨5613, 5629, 512, 19, 5, 1⟩, ⟨5629, 5645, 512, 19, 5, 1⟩, ⟨5645, 5661, 512, 19, 5, 1⟩,
   ⟨5661, 5677, 512, 19, 5, 1⟩, ⟨5677, 5693, 512, 19, 5, 1⟩, ⟨5693, 5709, 512, 19, 5, 1⟩,
   ⟨5709, 5725, 512, 19, 5, 1⟩, ⟨5725, 5741, 512, 19, 5, 1⟩, ⟨5741, 5757, 512, 19, 5, 1⟩,
   ⟨5757, 5773, 512, 19, 5, 1⟩, ⟨5773, 5789, 512, 19, 5, 1⟩, ⟨5789, 5805, 512, 19, 5, 1⟩]
def pcp022_ev4_s1_boxes_c7 : List EvenFastBox :=
  [⟨5805, 5821, 512, 19, 5, 1⟩, ⟨5821, 5837, 512, 19, 5, 1⟩, ⟨5837, 5853, 512, 19, 5, 1⟩,
   ⟨5853, 5885, 512, 19, 6, 1⟩, ⟨5885, 5917, 512, 19, 5, 1⟩, ⟨5917, 5949, 512, 19, 5, 1⟩,
   ⟨5949, 5981, 512, 19, 5, 1⟩, ⟨5981, 6013, 512, 19, 5, 1⟩, ⟨6013, 6045, 512, 19, 5, 1⟩,
   ⟨6045, 6077, 512, 19, 5, 1⟩, ⟨6077, 6109, 512, 19, 5, 1⟩, ⟨6109, 6141, 512, 19, 4, 1⟩,
   ⟨6141, 6173, 512, 19, 4, 1⟩, ⟨6173, 6205, 512, 18, 4, 1⟩, ⟨6205, 6237, 512, 18, 4, 1⟩,
   ⟨6237, 6269, 512, 18, 4, 1⟩, ⟨6269, 6301, 512, 18, 4, 1⟩, ⟨6301, 6333, 512, 18, 4, 1⟩,
   ⟨6333, 6365, 512, 18, 4, 1⟩, ⟨6365, 6397, 512, 18, 4, 1⟩, ⟨6397, 6429, 512, 18, 4, 1⟩,
   ⟨6429, 6461, 512, 18, 4, 1⟩, ⟨6461, 6493, 512, 18, 4, 1⟩, ⟨6493, 6525, 512, 18, 4, 1⟩,
   ⟨6525, 6557, 512, 18, 4, 1⟩, ⟨6557, 6589, 512, 18, 4, 1⟩, ⟨6589, 6653, 512, 18, 6, 2⟩,
   ⟨6653, 6717, 512, 18, 5, 1⟩, ⟨6717, 6781, 512, 18, 4, 1⟩, ⟨6781, 6845, 512, 18, 4, 1⟩,
   ⟨6845, 6909, 512, 18, 4, 1⟩, ⟨6909, 6973, 512, 18, 4, 1⟩, ⟨6973, 7037, 512, 18, 4, 1⟩,
   ⟨7037, 7101, 512, 18, 4, 1⟩, ⟨7101, 7165, 512, 18, 4, 1⟩, ⟨7165, 7229, 512, 18, 4, 1⟩,
   ⟨7229, 7293, 512, 17, 4, 1⟩, ⟨7293, 7357, 512, 17, 4, 1⟩, ⟨7357, 7421, 512, 17, 4, 1⟩,
   ⟨7421, 7485, 512, 17, 4, 1⟩, ⟨7485, 7549, 512, 17, 4, 1⟩, ⟨7549, 7613, 512, 17, 4, 1⟩,
   ⟨7613, 7677, 512, 17, 3, 1⟩, ⟨7677, 7741, 512, 17, 3, 1⟩, ⟨7741, 7805, 512, 17, 3, 1⟩,
   ⟨7805, 7869, 512, 17, 3, 1⟩, ⟨7869, 7933, 512, 17, 3, 1⟩, ⟨7933, 7997, 512, 17, 3, 1⟩,
   ⟨7997, 8125, 512, 17, 5, 1⟩, ⟨8125, 8253, 512, 17, 4, 1⟩, ⟨8253, 8381, 512, 16, 4, 1⟩,
   ⟨8381, 8509, 512, 16, 4, 1⟩, ⟨8509, 8637, 512, 16, 4, 1⟩, ⟨8637, 8765, 512, 16, 4, 1⟩,
   ⟨8765, 8893, 512, 16, 3, 1⟩, ⟨8893, 9021, 512, 16, 3, 1⟩, ⟨9021, 9149, 512, 16, 3, 1⟩,
   ⟨9149, 9277, 512, 16, 3, 1⟩, ⟨9277, 9405, 512, 15, 3, 1⟩, ⟨9405, 9533, 512, 15, 3, 1⟩]
def pcp022_ev4_s1_boxes_c8 : List EvenFastBox :=
  [⟨9533, 9661, 512, 15, 3, 1⟩, ⟨9661, 9789, 512, 15, 3, 1⟩, ⟨9789, 9917, 512, 15, 3, 1⟩,
   ⟨9917, 10045, 512, 15, 3, 1⟩, ⟨10045, 10173, 512, 15, 3, 1⟩, ⟨10173, 10301, 512, 15, 3, 1⟩,
   ⟨10301, 10429, 512, 14, 3, 1⟩, ⟨10429, 10557, 512, 14, 3, 1⟩, ⟨10557, 10685, 512, 14, 3, 1⟩,
   ⟨10685, 10813, 512, 14, 3, 1⟩, ⟨10813, 11069, 512, 14, 4, 1⟩, ⟨11069, 11325, 512, 14, 4, 1⟩,
   ⟨11325, 11581, 512, 13, 3, 1⟩, ⟨11581, 11837, 512, 13, 3, 1⟩, ⟨11837, 12093, 512, 13, 3, 1⟩,
   ⟨12093, 12349, 512, 13, 3, 1⟩, ⟨12349, 12605, 512, 12, 3, 1⟩, ⟨12605, 12861, 512, 12, 3, 1⟩,
   ⟨12861, 13117, 512, 12, 3, 1⟩, ⟨13117, 13373, 512, 12, 3, 1⟩, ⟨13373, 13629, 512, 11, 3, 1⟩,
   ⟨13629, 13885, 512, 11, 3, 1⟩, ⟨13885, 14141, 512, 11, 3, 1⟩, ⟨14141, 14397, 512, 11, 3, 1⟩,
   ⟨14397, 14653, 512, 10, 3, 1⟩, ⟨14653, 14909, 512, 10, 3, 1⟩, ⟨14909, 15165, 512, 10, 3, 1⟩,
   ⟨15165, 15421, 512, 10, 3, 1⟩, ⟨15421, 15677, 512, 9, 3, 1⟩, ⟨15677, 15933, 512, 9, 3, 1⟩,
   ⟨15933, 16189, 512, 9, 3, 1⟩, ⟨16189, 16701, 512, 9, 4, 1⟩, ⟨16701, 17213, 512, 8, 3, 1⟩,
   ⟨17213, 17725, 512, 8, 3, 1⟩, ⟨17725, 18237, 512, 7, 3, 1⟩, ⟨18237, 18749, 512, 7, 3, 1⟩,
   ⟨18749, 19261, 512, 6, 3, 1⟩, ⟨19261, 19773, 512, 6, 3, 1⟩, ⟨19773, 20285, 512, 5, 3, 1⟩,
   ⟨20285, 20797, 512, 5, 3, 1⟩, ⟨20797, 21309, 512, 4, 3, 1⟩, ⟨21309, 21821, 512, 4, 3, 1⟩,
   ⟨21821, 22333, 512, 3, 3, 1⟩, ⟨22333, 22845, 512, 3, 3, 1⟩, ⟨22845, 23357, 512, 2, 2, 1⟩,
   ⟨23357, 23869, 512, 2, 2, 1⟩, ⟨23869, 24576, 512, 1, 1, 1⟩]
def pcp022_ev4_s1_boxes : List EvenFastBox :=
  pcp022_ev4_s1_boxes_c0 ++ pcp022_ev4_s1_boxes_c1 ++ pcp022_ev4_s1_boxes_c2 ++
  pcp022_ev4_s1_boxes_c3 ++ pcp022_ev4_s1_boxes_c4 ++ pcp022_ev4_s1_boxes_c5 ++
  pcp022_ev4_s1_boxes_c6 ++ pcp022_ev4_s1_boxes_c7 ++ pcp022_ev4_s1_boxes_c8
private theorem pcp022_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      3429 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      2749 512 (pcp022_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_59 <|
  hr
private theorem pcp022_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      3705 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      3429 512 (pcp022_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_119 <|
  hr
private theorem pcp022_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4017 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      3705 512 (pcp022_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_179 <|
  hr
private theorem pcp022_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4497 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4017 512 (pcp022_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_239 <|
  hr
private theorem pcp022_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4961 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4497 512 (pcp022_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_299 <|
  hr
private theorem pcp022_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      5201 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      4961 512 (pcp022_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_359 <|
  hr
private theorem pcp022_ev4_s1_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      5805 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      5201 512 (pcp022_ev4_s1_boxes_c6 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_395 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_396 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_397 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_398 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_399 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_400 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_401 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_402 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_403 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_404 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_405 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_406 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_407 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_408 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_409 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_410 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_411 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_412 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_413 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_414 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_415 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_416 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_417 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_418 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_419 <|
  hr
private theorem pcp022_ev4_s1_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      9533 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      5805 512 (pcp022_ev4_s1_boxes_c7 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_420 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_421 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_422 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_423 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_424 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_425 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_426 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_427 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_428 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_429 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_430 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_431 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_432 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_433 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_434 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_435 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_436 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_437 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_438 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_439 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_440 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_441 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_442 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_443 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_444 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_445 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_446 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_447 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_448 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_449 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_450 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_451 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_452 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_453 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_454 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_455 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_456 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_457 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_458 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_459 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_460 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_461 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_462 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_463 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_464 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_465 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_466 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_467 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_468 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_469 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_470 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_471 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_472 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_473 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_474 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_475 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_476 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_477 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_478 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_479 <|
  hr
private theorem pcp022_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      9533 512 pcp022_ev4_s1_boxes_c8 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_480 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_481 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_482 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_483 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_484 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_485 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_486 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_487 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_488 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_489 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_490 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_491 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_492 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_493 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_494 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_495 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_496 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_497 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_498 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_499 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_500 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_501 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_502 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_503 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_504 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_505 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_506 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_507 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_508 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_509 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_510 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_511 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_512 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_513 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_514 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_515 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_516 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_517 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_518 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_519 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_520 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_521 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_522 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_523 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_524 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_525 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp022_ev4_s1_526 <|
  checkEvenSegFast_nil (by decide)
theorem pcp022_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp022_m11 pcp022_m12 pcp022_m22
      pcp022_m11Col pcp022_m12Col pcp022_m22Col
      pcp022_hsI pcp022_hσI pcp022_heI
      4 48 1 24576 512
      2749 512 pcp022_ev4_s1_boxes = true :=
  pcp022_ev4_s1_ok_s0 <|
  pcp022_ev4_s1_ok_s1 <|
  pcp022_ev4_s1_ok_s2 <|
  pcp022_ev4_s1_ok_s3 <|
  pcp022_ev4_s1_ok_s4 <|
  pcp022_ev4_s1_ok_s5 <|
  pcp022_ev4_s1_ok_s6 <|
  pcp022_ev4_s1_ok_s7 <|
  pcp022_ev4_s1_ok_last

theorem pcp022_ev4_s1 :
    OnRect 5170 5184 13750 13835 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 4
        2749 512 24576 512) :=
  pcp022_evenSeg 4 2749 512 (by decide) 24576 512 (by decide)
    pcp022_ev4_s1_boxes rfl pcp022_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
