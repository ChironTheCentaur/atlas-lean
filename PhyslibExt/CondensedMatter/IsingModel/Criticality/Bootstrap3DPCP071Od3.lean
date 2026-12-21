/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP071Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[2583/2000,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp071_od3_s0_0 :
    pcp071_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_1 :
    pcp071_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_2 :
    pcp071_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_3 :
    pcp071_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_4 :
    pcp071_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_5 :
    pcp071_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_6 :
    pcp071_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_7 :
    pcp071_odBoxOk 3
      ⟨135, 136, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_8 :
    pcp071_odBoxOk 3
      ⟨272, 273, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_9 :
    pcp071_odBoxOk 3
      ⟨273, 274, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_10 :
    pcp071_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_11 :
    pcp071_odBoxOk 3
      ⟨550, 551, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_12 :
    pcp071_odBoxOk 3
      ⟨551, 552, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp071_od3_s0_13 :
    pcp071_odBoxOk 3
      ⟨2208, 2209, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp071_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 16, 1, true⟩,
   ⟨272, 273, 64, 44, 14, 1, true⟩, ⟨273, 274, 64, 44, 14, 1, true⟩,
   ⟨274, 275, 64, 44, 14, 4, true⟩, ⟨550, 551, 128, 44, 14, 4, true⟩,
   ⟨551, 552, 128, 44, 16, 4, true⟩, ⟨2208, 2209, 512, 50, 16, 5, true⟩]
theorem pcp071_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 2209 512 128 32 pcp071_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp071_od3_s0 :
    OnRect 5170 5184 12915 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 3
        128 32 2209 512) :=
  pcp071_oddSeg 3 128 32 (by decide) 2209 512 (by decide)
    pcp071_od3_s0_boxes rfl pcp071_od3_s0_ok

theorem pcp071_od3_s1_0 :
    pcp071_odBoxOk 3
      ⟨2505, 2507, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_1 :
    pcp071_odBoxOk 3
      ⟨2507, 2511, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_2 :
    pcp071_odBoxOk 3
      ⟨2511, 2519, 512, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_3 :
    pcp071_odBoxOk 3
      ⟨2519, 2527, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_4 :
    pcp071_odBoxOk 3
      ⟨2527, 2535, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_5 :
    pcp071_odBoxOk 3
      ⟨2535, 2543, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_6 :
    pcp071_odBoxOk 3
      ⟨2543, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_7 :
    pcp071_odBoxOk 3
      ⟨2551, 2559, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_8 :
    pcp071_odBoxOk 3
      ⟨2559, 2575, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_9 :
    pcp071_odBoxOk 3
      ⟨2575, 2591, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_10 :
    pcp071_odBoxOk 3
      ⟨2591, 2607, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_11 :
    pcp071_odBoxOk 3
      ⟨2607, 2623, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_12 :
    pcp071_odBoxOk 3
      ⟨2623, 2639, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_13 :
    pcp071_odBoxOk 3
      ⟨2639, 2655, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_14 :
    pcp071_odBoxOk 3
      ⟨2655, 2671, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_15 :
    pcp071_odBoxOk 3
      ⟨2671, 2687, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_16 :
    pcp071_odBoxOk 3
      ⟨2687, 2703, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_17 :
    pcp071_odBoxOk 3
      ⟨2703, 2719, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_18 :
    pcp071_odBoxOk 3
      ⟨2719, 2735, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_19 :
    pcp071_odBoxOk 3
      ⟨2735, 2751, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_20 :
    pcp071_odBoxOk 3
      ⟨2751, 2767, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_21 :
    pcp071_odBoxOk 3
      ⟨2767, 2783, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_22 :
    pcp071_odBoxOk 3
      ⟨2783, 2799, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_23 :
    pcp071_odBoxOk 3
      ⟨2799, 2815, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_24 :
    pcp071_odBoxOk 3
      ⟨2815, 2847, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_25 :
    pcp071_odBoxOk 3
      ⟨2847, 2879, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_26 :
    pcp071_odBoxOk 3
      ⟨2879, 2911, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_27 :
    pcp071_odBoxOk 3
      ⟨2911, 2943, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_28 :
    pcp071_odBoxOk 3
      ⟨2943, 2975, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_29 :
    pcp071_odBoxOk 3
      ⟨2975, 3007, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_30 :
    pcp071_odBoxOk 3
      ⟨3007, 3039, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_31 :
    pcp071_odBoxOk 3
      ⟨3039, 3071, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_32 :
    pcp071_odBoxOk 3
      ⟨3071, 3103, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_33 :
    pcp071_odBoxOk 3
      ⟨3103, 3135, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_34 :
    pcp071_odBoxOk 3
      ⟨3135, 3167, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_35 :
    pcp071_odBoxOk 3
      ⟨3167, 3199, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_36 :
    pcp071_odBoxOk 3
      ⟨3199, 3231, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_37 :
    pcp071_odBoxOk 3
      ⟨3231, 3263, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_38 :
    pcp071_odBoxOk 3
      ⟨3263, 3295, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_39 :
    pcp071_odBoxOk 3
      ⟨3295, 3327, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_40 :
    pcp071_odBoxOk 3
      ⟨3327, 3359, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_41 :
    pcp071_odBoxOk 3
      ⟨3359, 3391, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_42 :
    pcp071_odBoxOk 3
      ⟨3391, 3423, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_43 :
    pcp071_odBoxOk 3
      ⟨3423, 3455, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_44 :
    pcp071_odBoxOk 3
      ⟨3455, 3487, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_45 :
    pcp071_odBoxOk 3
      ⟨3487, 3519, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_46 :
    pcp071_odBoxOk 3
      ⟨3519, 3551, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_47 :
    pcp071_odBoxOk 3
      ⟨3551, 3583, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_48 :
    pcp071_odBoxOk 3
      ⟨3583, 3615, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_49 :
    pcp071_odBoxOk 3
      ⟨3615, 3647, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_50 :
    pcp071_odBoxOk 3
      ⟨3647, 3679, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_51 :
    pcp071_odBoxOk 3
      ⟨3679, 3711, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_52 :
    pcp071_odBoxOk 3
      ⟨3711, 3743, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_53 :
    pcp071_odBoxOk 3
      ⟨3743, 3775, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_54 :
    pcp071_odBoxOk 3
      ⟨3775, 3807, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_55 :
    pcp071_odBoxOk 3
      ⟨3807, 3839, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_56 :
    pcp071_odBoxOk 3
      ⟨3839, 3871, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_57 :
    pcp071_odBoxOk 3
      ⟨3871, 3903, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_58 :
    pcp071_odBoxOk 3
      ⟨3903, 3935, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_59 :
    pcp071_odBoxOk 3
      ⟨3935, 3967, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_60 :
    pcp071_odBoxOk 3
      ⟨3967, 3999, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_61 :
    pcp071_odBoxOk 3
      ⟨3999, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_62 :
    pcp071_odBoxOk 3
      ⟨4031, 4063, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_63 :
    pcp071_odBoxOk 3
      ⟨4063, 4095, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_64 :
    pcp071_odBoxOk 3
      ⟨4095, 4127, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_65 :
    pcp071_odBoxOk 3
      ⟨4127, 4159, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_66 :
    pcp071_odBoxOk 3
      ⟨4159, 4191, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_67 :
    pcp071_odBoxOk 3
      ⟨4191, 4255, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_68 :
    pcp071_odBoxOk 3
      ⟨4255, 4319, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_69 :
    pcp071_odBoxOk 3
      ⟨4319, 4383, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_70 :
    pcp071_odBoxOk 3
      ⟨4383, 4447, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_71 :
    pcp071_odBoxOk 3
      ⟨4447, 4511, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_72 :
    pcp071_odBoxOk 3
      ⟨4511, 4575, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_73 :
    pcp071_odBoxOk 3
      ⟨4575, 4639, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_74 :
    pcp071_odBoxOk 3
      ⟨4639, 4703, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_75 :
    pcp071_odBoxOk 3
      ⟨4703, 4767, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_76 :
    pcp071_odBoxOk 3
      ⟨4767, 4831, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_77 :
    pcp071_odBoxOk 3
      ⟨4831, 4895, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_78 :
    pcp071_odBoxOk 3
      ⟨4895, 4959, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_79 :
    pcp071_odBoxOk 3
      ⟨4959, 5023, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_80 :
    pcp071_odBoxOk 3
      ⟨5023, 5087, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_81 :
    pcp071_odBoxOk 3
      ⟨5087, 5151, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_82 :
    pcp071_odBoxOk 3
      ⟨5151, 5215, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_83 :
    pcp071_odBoxOk 3
      ⟨5215, 5279, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_84 :
    pcp071_odBoxOk 3
      ⟨5279, 5407, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_85 :
    pcp071_odBoxOk 3
      ⟨5407, 5535, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_86 :
    pcp071_odBoxOk 3
      ⟨5535, 5663, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_87 :
    pcp071_odBoxOk 3
      ⟨5663, 5791, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_88 :
    pcp071_odBoxOk 3
      ⟨5791, 5919, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_89 :
    pcp071_odBoxOk 3
      ⟨5919, 6047, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_90 :
    pcp071_odBoxOk 3
      ⟨6047, 6175, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_91 :
    pcp071_odBoxOk 3
      ⟨6175, 6303, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_92 :
    pcp071_odBoxOk 3
      ⟨6303, 6431, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_93 :
    pcp071_odBoxOk 3
      ⟨6431, 6559, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_94 :
    pcp071_odBoxOk 3
      ⟨6559, 6687, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_95 :
    pcp071_odBoxOk 3
      ⟨6687, 6815, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_96 :
    pcp071_odBoxOk 3
      ⟨6815, 6943, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_97 :
    pcp071_odBoxOk 3
      ⟨6943, 7071, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_98 :
    pcp071_odBoxOk 3
      ⟨7071, 7199, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_99 :
    pcp071_odBoxOk 3
      ⟨7199, 7455, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_100 :
    pcp071_odBoxOk 3
      ⟨7455, 7711, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_101 :
    pcp071_odBoxOk 3
      ⟨7711, 7967, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_102 :
    pcp071_odBoxOk 3
      ⟨7967, 8223, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_103 :
    pcp071_odBoxOk 3
      ⟨8223, 8479, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_104 :
    pcp071_odBoxOk 3
      ⟨8479, 8735, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_105 :
    pcp071_odBoxOk 3
      ⟨8735, 8991, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_106 :
    pcp071_odBoxOk 3
      ⟨8991, 9247, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_107 :
    pcp071_odBoxOk 3
      ⟨9247, 9503, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_108 :
    pcp071_odBoxOk 3
      ⟨9503, 9759, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_109 :
    pcp071_odBoxOk 3
      ⟨9759, 10015, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_110 :
    pcp071_odBoxOk 3
      ⟨10015, 10271, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_111 :
    pcp071_odBoxOk 3
      ⟨10271, 10527, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_112 :
    pcp071_odBoxOk 3
      ⟨10527, 11039, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_113 :
    pcp071_odBoxOk 3
      ⟨11039, 11551, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_114 :
    pcp071_odBoxOk 3
      ⟨11551, 12063, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_115 :
    pcp071_odBoxOk 3
      ⟨12063, 12575, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_116 :
    pcp071_odBoxOk 3
      ⟨12575, 13087, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_117 :
    pcp071_odBoxOk 3
      ⟨13087, 13599, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_118 :
    pcp071_odBoxOk 3
      ⟨13599, 14111, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_119 :
    pcp071_odBoxOk 3
      ⟨14111, 14623, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_120 :
    pcp071_odBoxOk 3
      ⟨14623, 15135, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_121 :
    pcp071_odBoxOk 3
      ⟨15135, 15647, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_122 :
    pcp071_odBoxOk 3
      ⟨15647, 16159, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_123 :
    pcp071_odBoxOk 3
      ⟨16159, 16671, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_124 :
    pcp071_odBoxOk 3
      ⟨16671, 17183, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_125 :
    pcp071_odBoxOk 3
      ⟨17183, 18207, 512, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_126 :
    pcp071_odBoxOk 3
      ⟨18207, 19231, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_127 :
    pcp071_odBoxOk 3
      ⟨19231, 20255, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_128 :
    pcp071_odBoxOk 3
      ⟨20255, 21279, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_129 :
    pcp071_odBoxOk 3
      ⟨21279, 22303, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_130 :
    pcp071_odBoxOk 3
      ⟨22303, 23327, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od3_s1_131 :
    pcp071_odBoxOk 3
      ⟨23327, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp071_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2505, 2507, 512, 50, 16, 1, false⟩, ⟨2507, 2511, 512, 44, 15, 1, false⟩,
   ⟨2511, 2519, 512, 44, 16, 2, false⟩, ⟨2519, 2527, 512, 44, 14, 1, false⟩,
   ⟨2527, 2535, 512, 44, 13, 1, false⟩, ⟨2535, 2543, 512, 44, 12, 1, false⟩,
   ⟨2543, 2551, 512, 44, 12, 1, false⟩, ⟨2551, 2559, 512, 44, 12, 1, false⟩,
   ⟨2559, 2575, 512, 44, 14, 1, false⟩, ⟨2575, 2591, 512, 43, 13, 1, false⟩,
   ⟨2591, 2607, 512, 43, 12, 1, false⟩, ⟨2607, 2623, 512, 43, 12, 1, false⟩,
   ⟨2623, 2639, 512, 43, 12, 1, false⟩, ⟨2639, 2655, 512, 43, 11, 1, false⟩,
   ⟨2655, 2671, 512, 43, 11, 1, false⟩, ⟨2671, 2687, 512, 43, 11, 1, false⟩,
   ⟨2687, 2703, 512, 43, 11, 1, false⟩, ⟨2703, 2719, 512, 43, 11, 1, false⟩,
   ⟨2719, 2735, 512, 43, 11, 1, false⟩, ⟨2735, 2751, 512, 43, 10, 1, false⟩,
   ⟨2751, 2767, 512, 43, 10, 1, false⟩, ⟨2767, 2783, 512, 43, 10, 1, false⟩,
   ⟨2783, 2799, 512, 43, 10, 1, false⟩, ⟨2799, 2815, 512, 43, 10, 1, false⟩,
   ⟨2815, 2847, 512, 43, 13, 1, false⟩, ⟨2847, 2879, 512, 43, 12, 1, false⟩,
   ⟨2879, 2911, 512, 43, 12, 1, false⟩, ⟨2911, 2943, 512, 43, 11, 1, false⟩,
   ⟨2943, 2975, 512, 43, 11, 1, false⟩, ⟨2975, 3007, 512, 43, 11, 1, false⟩,
   ⟨3007, 3039, 512, 43, 11, 1, false⟩, ⟨3039, 3071, 512, 43, 11, 1, false⟩,
   ⟨3071, 3103, 512, 43, 11, 1, false⟩, ⟨3103, 3135, 512, 42, 10, 1, false⟩,
   ⟨3135, 3167, 512, 42, 10, 1, false⟩, ⟨3167, 3199, 512, 42, 10, 1, false⟩,
   ⟨3199, 3231, 512, 42, 10, 1, false⟩, ⟨3231, 3263, 512, 42, 10, 1, false⟩,
   ⟨3263, 3295, 512, 42, 10, 1, false⟩, ⟨3295, 3327, 512, 42, 10, 1, false⟩,
   ⟨3327, 3359, 512, 42, 10, 1, false⟩, ⟨3359, 3391, 512, 42, 10, 1, false⟩,
   ⟨3391, 3423, 512, 42, 10, 1, false⟩, ⟨3423, 3455, 512, 42, 10, 1, false⟩,
   ⟨3455, 3487, 512, 42, 10, 1, false⟩, ⟨3487, 3519, 512, 42, 10, 1, false⟩,
   ⟨3519, 3551, 512, 42, 9, 1, false⟩, ⟨3551, 3583, 512, 42, 9, 1, false⟩,
   ⟨3583, 3615, 512, 42, 9, 1, false⟩, ⟨3615, 3647, 512, 41, 9, 1, false⟩,
   ⟨3647, 3679, 512, 41, 9, 1, false⟩, ⟨3679, 3711, 512, 41, 9, 1, false⟩,
   ⟨3711, 3743, 512, 41, 9, 1, false⟩, ⟨3743, 3775, 512, 41, 9, 1, false⟩,
   ⟨3775, 3807, 512, 41, 9, 1, false⟩, ⟨3807, 3839, 512, 41, 9, 1, false⟩,
   ⟨3839, 3871, 512, 41, 9, 1, false⟩, ⟨3871, 3903, 512, 41, 8, 1, false⟩,
   ⟨3903, 3935, 512, 41, 8, 1, false⟩, ⟨3935, 3967, 512, 41, 8, 1, false⟩]
def pcp071_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨3967, 3999, 512, 41, 8, 1, false⟩, ⟨3999, 4031, 512, 41, 8, 1, false⟩,
   ⟨4031, 4063, 512, 41, 8, 1, false⟩, ⟨4063, 4095, 512, 41, 8, 1, false⟩,
   ⟨4095, 4127, 512, 41, 8, 1, false⟩, ⟨4127, 4159, 512, 40, 8, 1, false⟩,
   ⟨4159, 4191, 512, 40, 7, 1, false⟩, ⟨4191, 4255, 512, 40, 11, 1, false⟩,
   ⟨4255, 4319, 512, 40, 9, 1, false⟩, ⟨4319, 4383, 512, 40, 9, 1, false⟩,
   ⟨4383, 4447, 512, 40, 8, 1, false⟩, ⟨4447, 4511, 512, 40, 8, 1, false⟩,
   ⟨4511, 4575, 512, 40, 8, 1, false⟩, ⟨4575, 4639, 512, 40, 7, 1, false⟩,
   ⟨4639, 4703, 512, 39, 7, 1, false⟩, ⟨4703, 4767, 512, 39, 7, 1, false⟩,
   ⟨4767, 4831, 512, 39, 7, 1, false⟩, ⟨4831, 4895, 512, 39, 7, 1, false⟩,
   ⟨4895, 4959, 512, 39, 7, 1, false⟩, ⟨4959, 5023, 512, 39, 7, 1, false⟩,
   ⟨5023, 5087, 512, 39, 7, 1, false⟩, ⟨5087, 5151, 512, 39, 6, 1, false⟩,
   ⟨5151, 5215, 512, 38, 6, 1, false⟩, ⟨5215, 5279, 512, 38, 6, 1, false⟩,
   ⟨5279, 5407, 512, 38, 10, 1, false⟩, ⟨5407, 5535, 512, 38, 8, 1, false⟩,
   ⟨5535, 5663, 512, 38, 7, 1, false⟩, ⟨5663, 5791, 512, 37, 7, 1, false⟩,
   ⟨5791, 5919, 512, 37, 7, 1, false⟩, ⟨5919, 6047, 512, 37, 6, 1, false⟩,
   ⟨6047, 6175, 512, 37, 6, 1, false⟩, ⟨6175, 6303, 512, 36, 6, 1, false⟩,
   ⟨6303, 6431, 512, 36, 5, 1, false⟩, ⟨6431, 6559, 512, 36, 5, 1, false⟩,
   ⟨6559, 6687, 512, 36, 5, 1, false⟩, ⟨6687, 6815, 512, 35, 5, 1, false⟩,
   ⟨6815, 6943, 512, 35, 5, 1, false⟩, ⟨6943, 7071, 512, 35, 5, 1, false⟩,
   ⟨7071, 7199, 512, 35, 5, 1, false⟩, ⟨7199, 7455, 512, 34, 7, 1, false⟩,
   ⟨7455, 7711, 512, 34, 6, 1, false⟩, ⟨7711, 7967, 512, 33, 6, 1, false⟩,
   ⟨7967, 8223, 512, 33, 5, 1, false⟩, ⟨8223, 8479, 512, 32, 5, 1, false⟩,
   ⟨8479, 8735, 512, 32, 5, 1, false⟩, ⟨8735, 8991, 512, 31, 5, 1, false⟩,
   ⟨8991, 9247, 512, 31, 5, 1, false⟩, ⟨9247, 9503, 512, 30, 6, 0, false⟩,
   ⟨9503, 9759, 512, 30, 6, 0, false⟩, ⟨9759, 10015, 512, 29, 5, 0, false⟩,
   ⟨10015, 10271, 512, 29, 5, 0, false⟩, ⟨10271, 10527, 512, 28, 5, 0, false⟩,
   ⟨10527, 11039, 512, 28, 7, 1, false⟩, ⟨11039, 11551, 512, 27, 6, 1, false⟩,
   ⟨11551, 12063, 512, 26, 7, 0, false⟩, ⟨12063, 12575, 512, 25, 6, 0, false⟩,
   ⟨12575, 13087, 512, 24, 5, 0, false⟩, ⟨13087, 13599, 512, 23, 5, 0, false⟩,
   ⟨13599, 14111, 512, 22, 5, 0, false⟩, ⟨14111, 14623, 512, 21, 5, 0, false⟩]
def pcp071_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨14623, 15135, 512, 20, 4, 0, false⟩, ⟨15135, 15647, 512, 19, 4, 0, false⟩,
   ⟨15647, 16159, 512, 18, 4, 0, false⟩, ⟨16159, 16671, 512, 17, 4, 0, false⟩,
   ⟨16671, 17183, 512, 16, 4, 0, false⟩, ⟨17183, 18207, 512, 15, 7, 1, false⟩,
   ⟨18207, 19231, 512, 13, 6, 0, false⟩, ⟨19231, 20255, 512, 11, 5, 0, false⟩,
   ⟨20255, 21279, 512, 9, 5, 0, false⟩, ⟨21279, 22303, 512, 7, 5, 0, false⟩,
   ⟨22303, 23327, 512, 5, 4, 0, false⟩, ⟨23327, 24576, 512, 3, 3, 0, false⟩]
def pcp071_od3_s1_boxes : List OddFastBox :=
  pcp071_od3_s1_boxes_c0 ++ pcp071_od3_s1_boxes_c1 ++ pcp071_od3_s1_boxes_c2
private theorem pcp071_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      3967 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      2505 512 (pcp071_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_59 <|
  hr
private theorem pcp071_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      14623 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      3967 512 (pcp071_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_119 <|
  hr
private theorem pcp071_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      14623 512 pcp071_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od3_s1_131 <|
  checkOddSegFast_nil (by decide)
theorem pcp071_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 3 48 1 24576 512
      2505 512 pcp071_od3_s1_boxes = true :=
  pcp071_od3_s1_ok_s0 <|
  pcp071_od3_s1_ok_s1 <|
  pcp071_od3_s1_ok_last

theorem pcp071_od3_s1 :
    OnRect 5170 5184 12915 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 3
        2505 512 24576 512) :=
  pcp071_oddSeg 3 2505 512 (by decide) 24576 512 (by decide)
    pcp071_od3_s1_boxes rfl pcp071_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
