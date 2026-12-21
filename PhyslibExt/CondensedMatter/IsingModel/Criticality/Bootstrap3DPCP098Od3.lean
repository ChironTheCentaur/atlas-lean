/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP098Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[123/100,99/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp098_od3_s0_0 :
    pcp098_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_1 :
    pcp098_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_2 :
    pcp098_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_3 :
    pcp098_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_4 :
    pcp098_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_5 :
    pcp098_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_6 :
    pcp098_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_7 :
    pcp098_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_8 :
    pcp098_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_9 :
    pcp098_odBoxOk 3
      ⟨552, 553, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_10 :
    pcp098_odBoxOk 3
      ⟨553, 554, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od3_s0_11 :
    pcp098_odBoxOk 3
      ⟨2216, 2217, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp098_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 1, true⟩, ⟨65, 66, 16, 44, 12, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 13, 1, true⟩,
   ⟨135, 136, 32, 44, 14, 1, true⟩, ⟨136, 137, 32, 44, 14, 4, true⟩,
   ⟨274, 275, 64, 44, 14, 1, true⟩, ⟨275, 276, 64, 44, 14, 4, true⟩,
   ⟨552, 553, 128, 44, 14, 4, true⟩, ⟨553, 554, 128, 44, 16, 4, true⟩,
   ⟨2216, 2217, 512, 50, 18, 5, true⟩]
theorem pcp098_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 2217 512 64 16 pcp098_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp098_od3_s0 :
    OnRect 1024 1027 2460 2475 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp098_alpha 48 1 3
        64 16 2217 512) :=
  pcp098_oddSeg 3 64 16 (by decide) 2217 512 (by decide)
    pcp098_od3_s0_boxes rfl pcp098_od3_s0_ok

theorem pcp098_od3_s1_0 :
    pcp098_odBoxOk 3
      ⟨2449, 2451, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_1 :
    pcp098_odBoxOk 3
      ⟨2451, 2455, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_2 :
    pcp098_odBoxOk 3
      ⟨2455, 2463, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_3 :
    pcp098_odBoxOk 3
      ⟨2463, 2471, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_4 :
    pcp098_odBoxOk 3
      ⟨2471, 2479, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_5 :
    pcp098_odBoxOk 3
      ⟨2479, 2487, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_6 :
    pcp098_odBoxOk 3
      ⟨2487, 2503, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_7 :
    pcp098_odBoxOk 3
      ⟨2503, 2519, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_8 :
    pcp098_odBoxOk 3
      ⟨2519, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_9 :
    pcp098_odBoxOk 3
      ⟨2535, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_10 :
    pcp098_odBoxOk 3
      ⟨2551, 2567, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_11 :
    pcp098_odBoxOk 3
      ⟨2567, 2583, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_12 :
    pcp098_odBoxOk 3
      ⟨2583, 2599, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_13 :
    pcp098_odBoxOk 3
      ⟨2599, 2615, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_14 :
    pcp098_odBoxOk 3
      ⟨2615, 2631, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_15 :
    pcp098_odBoxOk 3
      ⟨2631, 2663, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_16 :
    pcp098_odBoxOk 3
      ⟨2663, 2695, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_17 :
    pcp098_odBoxOk 3
      ⟨2695, 2727, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_18 :
    pcp098_odBoxOk 3
      ⟨2727, 2759, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_19 :
    pcp098_odBoxOk 3
      ⟨2759, 2791, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_20 :
    pcp098_odBoxOk 3
      ⟨2791, 2823, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_21 :
    pcp098_odBoxOk 3
      ⟨2823, 2855, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_22 :
    pcp098_odBoxOk 3
      ⟨2855, 2887, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_23 :
    pcp098_odBoxOk 3
      ⟨2887, 2919, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_24 :
    pcp098_odBoxOk 3
      ⟨2919, 2951, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_25 :
    pcp098_odBoxOk 3
      ⟨2951, 2983, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_26 :
    pcp098_odBoxOk 3
      ⟨2983, 3015, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_27 :
    pcp098_odBoxOk 3
      ⟨3015, 3047, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_28 :
    pcp098_odBoxOk 3
      ⟨3047, 3079, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_29 :
    pcp098_odBoxOk 3
      ⟨3079, 3111, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_30 :
    pcp098_odBoxOk 3
      ⟨3111, 3143, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_31 :
    pcp098_odBoxOk 3
      ⟨3143, 3175, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_32 :
    pcp098_odBoxOk 3
      ⟨3175, 3207, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_33 :
    pcp098_odBoxOk 3
      ⟨3207, 3239, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_34 :
    pcp098_odBoxOk 3
      ⟨3239, 3271, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_35 :
    pcp098_odBoxOk 3
      ⟨3271, 3303, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_36 :
    pcp098_odBoxOk 3
      ⟨3303, 3335, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_37 :
    pcp098_odBoxOk 3
      ⟨3335, 3367, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_38 :
    pcp098_odBoxOk 3
      ⟨3367, 3399, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_39 :
    pcp098_odBoxOk 3
      ⟨3399, 3431, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_40 :
    pcp098_odBoxOk 3
      ⟨3431, 3463, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_41 :
    pcp098_odBoxOk 3
      ⟨3463, 3495, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_42 :
    pcp098_odBoxOk 3
      ⟨3495, 3527, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_43 :
    pcp098_odBoxOk 3
      ⟨3527, 3559, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_44 :
    pcp098_odBoxOk 3
      ⟨3559, 3591, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_45 :
    pcp098_odBoxOk 3
      ⟨3591, 3623, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_46 :
    pcp098_odBoxOk 3
      ⟨3623, 3655, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_47 :
    pcp098_odBoxOk 3
      ⟨3655, 3687, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_48 :
    pcp098_odBoxOk 3
      ⟨3687, 3719, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_49 :
    pcp098_odBoxOk 3
      ⟨3719, 3751, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_50 :
    pcp098_odBoxOk 3
      ⟨3751, 3783, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_51 :
    pcp098_odBoxOk 3
      ⟨3783, 3815, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_52 :
    pcp098_odBoxOk 3
      ⟨3815, 3847, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_53 :
    pcp098_odBoxOk 3
      ⟨3847, 3879, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_54 :
    pcp098_odBoxOk 3
      ⟨3879, 3911, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_55 :
    pcp098_odBoxOk 3
      ⟨3911, 3943, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_56 :
    pcp098_odBoxOk 3
      ⟨3943, 3975, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_57 :
    pcp098_odBoxOk 3
      ⟨3975, 4007, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_58 :
    pcp098_odBoxOk 3
      ⟨4007, 4039, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_59 :
    pcp098_odBoxOk 3
      ⟨4039, 4071, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_60 :
    pcp098_odBoxOk 3
      ⟨4071, 4103, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_61 :
    pcp098_odBoxOk 3
      ⟨4103, 4135, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_62 :
    pcp098_odBoxOk 3
      ⟨4135, 4167, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_63 :
    pcp098_odBoxOk 3
      ⟨4167, 4199, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_64 :
    pcp098_odBoxOk 3
      ⟨4199, 4231, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_65 :
    pcp098_odBoxOk 3
      ⟨4231, 4263, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_66 :
    pcp098_odBoxOk 3
      ⟨4263, 4295, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_67 :
    pcp098_odBoxOk 3
      ⟨4295, 4327, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_68 :
    pcp098_odBoxOk 3
      ⟨4327, 4359, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_69 :
    pcp098_odBoxOk 3
      ⟨4359, 4391, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_70 :
    pcp098_odBoxOk 3
      ⟨4391, 4423, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_71 :
    pcp098_odBoxOk 3
      ⟨4423, 4487, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_72 :
    pcp098_odBoxOk 3
      ⟨4487, 4551, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_73 :
    pcp098_odBoxOk 3
      ⟨4551, 4615, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_74 :
    pcp098_odBoxOk 3
      ⟨4615, 4679, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_75 :
    pcp098_odBoxOk 3
      ⟨4679, 4743, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_76 :
    pcp098_odBoxOk 3
      ⟨4743, 4807, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_77 :
    pcp098_odBoxOk 3
      ⟨4807, 4871, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_78 :
    pcp098_odBoxOk 3
      ⟨4871, 4935, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_79 :
    pcp098_odBoxOk 3
      ⟨4935, 4999, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_80 :
    pcp098_odBoxOk 3
      ⟨4999, 5063, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_81 :
    pcp098_odBoxOk 3
      ⟨5063, 5127, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_82 :
    pcp098_odBoxOk 3
      ⟨5127, 5191, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_83 :
    pcp098_odBoxOk 3
      ⟨5191, 5255, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_84 :
    pcp098_odBoxOk 3
      ⟨5255, 5319, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_85 :
    pcp098_odBoxOk 3
      ⟨5319, 5447, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_86 :
    pcp098_odBoxOk 3
      ⟨5447, 5575, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_87 :
    pcp098_odBoxOk 3
      ⟨5575, 5703, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_88 :
    pcp098_odBoxOk 3
      ⟨5703, 5831, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_89 :
    pcp098_odBoxOk 3
      ⟨5831, 5959, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_90 :
    pcp098_odBoxOk 3
      ⟨5959, 6087, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_91 :
    pcp098_odBoxOk 3
      ⟨6087, 6215, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_92 :
    pcp098_odBoxOk 3
      ⟨6215, 6343, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_93 :
    pcp098_odBoxOk 3
      ⟨6343, 6471, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_94 :
    pcp098_odBoxOk 3
      ⟨6471, 6599, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_95 :
    pcp098_odBoxOk 3
      ⟨6599, 6727, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_96 :
    pcp098_odBoxOk 3
      ⟨6727, 6855, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_97 :
    pcp098_odBoxOk 3
      ⟨6855, 6983, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_98 :
    pcp098_odBoxOk 3
      ⟨6983, 7239, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_99 :
    pcp098_odBoxOk 3
      ⟨7239, 7495, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_100 :
    pcp098_odBoxOk 3
      ⟨7495, 7751, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_101 :
    pcp098_odBoxOk 3
      ⟨7751, 8007, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_102 :
    pcp098_odBoxOk 3
      ⟨8007, 8263, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_103 :
    pcp098_odBoxOk 3
      ⟨8263, 8519, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_104 :
    pcp098_odBoxOk 3
      ⟨8519, 8775, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_105 :
    pcp098_odBoxOk 3
      ⟨8775, 9031, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_106 :
    pcp098_odBoxOk 3
      ⟨9031, 9287, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_107 :
    pcp098_odBoxOk 3
      ⟨9287, 9543, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_108 :
    pcp098_odBoxOk 3
      ⟨9543, 9799, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_109 :
    pcp098_odBoxOk 3
      ⟨9799, 10055, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_110 :
    pcp098_odBoxOk 3
      ⟨10055, 10567, 512, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_111 :
    pcp098_odBoxOk 3
      ⟨10567, 11079, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_112 :
    pcp098_odBoxOk 3
      ⟨11079, 11591, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_113 :
    pcp098_odBoxOk 3
      ⟨11591, 12103, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_114 :
    pcp098_odBoxOk 3
      ⟨12103, 12615, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_115 :
    pcp098_odBoxOk 3
      ⟨12615, 13127, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_116 :
    pcp098_odBoxOk 3
      ⟨13127, 13639, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_117 :
    pcp098_odBoxOk 3
      ⟨13639, 14151, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_118 :
    pcp098_odBoxOk 3
      ⟨14151, 14663, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_119 :
    pcp098_odBoxOk 3
      ⟨14663, 15175, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_120 :
    pcp098_odBoxOk 3
      ⟨15175, 15687, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_121 :
    pcp098_odBoxOk 3
      ⟨15687, 16199, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_122 :
    pcp098_odBoxOk 3
      ⟨16199, 16711, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_123 :
    pcp098_odBoxOk 3
      ⟨16711, 17735, 512, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_124 :
    pcp098_odBoxOk 3
      ⟨17735, 18759, 512, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_125 :
    pcp098_odBoxOk 3
      ⟨18759, 19783, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_126 :
    pcp098_odBoxOk 3
      ⟨19783, 20807, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_127 :
    pcp098_odBoxOk 3
      ⟨20807, 21831, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_128 :
    pcp098_odBoxOk 3
      ⟨21831, 22855, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_129 :
    pcp098_odBoxOk 3
      ⟨45710, 47431, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od3_s1_130 :
    pcp098_odBoxOk 3
      ⟨47431, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp098_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2449, 2451, 512, 50, 14, 1, false⟩, ⟨2451, 2455, 512, 44, 14, 1, false⟩,
   ⟨2455, 2463, 512, 44, 14, 1, false⟩, ⟨2463, 2471, 512, 44, 13, 1, false⟩,
   ⟨2471, 2479, 512, 44, 13, 1, false⟩, ⟨2479, 2487, 512, 44, 12, 1, false⟩,
   ⟨2487, 2503, 512, 44, 14, 1, false⟩, ⟨2503, 2519, 512, 44, 12, 1, false⟩,
   ⟨2519, 2535, 512, 44, 12, 1, false⟩, ⟨2535, 2551, 512, 44, 12, 1, false⟩,
   ⟨2551, 2567, 512, 44, 11, 1, false⟩, ⟨2567, 2583, 512, 43, 11, 1, false⟩,
   ⟨2583, 2599, 512, 43, 11, 1, false⟩, ⟨2599, 2615, 512, 43, 11, 1, false⟩,
   ⟨2615, 2631, 512, 43, 11, 1, false⟩, ⟨2631, 2663, 512, 43, 13, 1, false⟩,
   ⟨2663, 2695, 512, 43, 12, 1, false⟩, ⟨2695, 2727, 512, 43, 11, 1, false⟩,
   ⟨2727, 2759, 512, 43, 11, 1, false⟩, ⟨2759, 2791, 512, 43, 11, 1, false⟩,
   ⟨2791, 2823, 512, 43, 10, 1, false⟩, ⟨2823, 2855, 512, 43, 10, 1, false⟩,
   ⟨2855, 2887, 512, 43, 10, 1, false⟩, ⟨2887, 2919, 512, 43, 10, 1, false⟩,
   ⟨2919, 2951, 512, 43, 10, 1, false⟩, ⟨2951, 2983, 512, 43, 10, 1, false⟩,
   ⟨2983, 3015, 512, 43, 10, 1, false⟩, ⟨3015, 3047, 512, 43, 10, 1, false⟩,
   ⟨3047, 3079, 512, 43, 9, 1, false⟩, ⟨3079, 3111, 512, 42, 9, 1, false⟩,
   ⟨3111, 3143, 512, 42, 9, 1, false⟩, ⟨3143, 3175, 512, 42, 9, 1, false⟩,
   ⟨3175, 3207, 512, 42, 9, 1, false⟩, ⟨3207, 3239, 512, 42, 9, 1, false⟩,
   ⟨3239, 3271, 512, 42, 9, 1, false⟩, ⟨3271, 3303, 512, 42, 9, 1, false⟩,
   ⟨3303, 3335, 512, 42, 9, 1, false⟩, ⟨3335, 3367, 512, 42, 9, 1, false⟩,
   ⟨3367, 3399, 512, 42, 9, 1, false⟩, ⟨3399, 3431, 512, 42, 9, 1, false⟩,
   ⟨3431, 3463, 512, 42, 9, 1, false⟩, ⟨3463, 3495, 512, 42, 9, 1, false⟩,
   ⟨3495, 3527, 512, 42, 9, 1, false⟩, ⟨3527, 3559, 512, 42, 9, 1, false⟩,
   ⟨3559, 3591, 512, 42, 9, 1, false⟩, ⟨3591, 3623, 512, 41, 9, 1, false⟩,
   ⟨3623, 3655, 512, 41, 9, 1, false⟩, ⟨3655, 3687, 512, 41, 9, 1, false⟩,
   ⟨3687, 3719, 512, 41, 9, 1, false⟩, ⟨3719, 3751, 512, 41, 9, 1, false⟩,
   ⟨3751, 3783, 512, 41, 9, 1, false⟩, ⟨3783, 3815, 512, 41, 9, 1, false⟩,
   ⟨3815, 3847, 512, 41, 9, 1, false⟩, ⟨3847, 3879, 512, 41, 9, 1, false⟩,
   ⟨3879, 3911, 512, 41, 9, 1, false⟩, ⟨3911, 3943, 512, 41, 9, 1, false⟩,
   ⟨3943, 3975, 512, 41, 9, 1, false⟩, ⟨3975, 4007, 512, 41, 9, 1, false⟩,
   ⟨4007, 4039, 512, 41, 9, 1, false⟩, ⟨4039, 4071, 512, 41, 9, 1, false⟩]
def pcp098_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨4071, 4103, 512, 41, 9, 1, false⟩, ⟨4103, 4135, 512, 40, 9, 1, false⟩,
   ⟨4135, 4167, 512, 40, 9, 1, false⟩, ⟨4167, 4199, 512, 40, 8, 1, false⟩,
   ⟨4199, 4231, 512, 40, 8, 1, false⟩, ⟨4231, 4263, 512, 40, 8, 1, false⟩,
   ⟨4263, 4295, 512, 40, 8, 1, false⟩, ⟨4295, 4327, 512, 40, 8, 1, false⟩,
   ⟨4327, 4359, 512, 40, 8, 1, false⟩, ⟨4359, 4391, 512, 40, 8, 1, false⟩,
   ⟨4391, 4423, 512, 40, 8, 1, false⟩, ⟨4423, 4487, 512, 40, 11, 1, false⟩,
   ⟨4487, 4551, 512, 40, 9, 1, false⟩, ⟨4551, 4615, 512, 40, 9, 1, false⟩,
   ⟨4615, 4679, 512, 39, 8, 1, false⟩, ⟨4679, 4743, 512, 39, 8, 1, false⟩,
   ⟨4743, 4807, 512, 39, 7, 1, false⟩, ⟨4807, 4871, 512, 39, 7, 1, false⟩,
   ⟨4871, 4935, 512, 39, 7, 1, false⟩, ⟨4935, 4999, 512, 39, 7, 1, false⟩,
   ⟨4999, 5063, 512, 39, 7, 1, false⟩, ⟨5063, 5127, 512, 39, 7, 1, false⟩,
   ⟨5127, 5191, 512, 38, 7, 1, false⟩, ⟨5191, 5255, 512, 38, 6, 1, false⟩,
   ⟨5255, 5319, 512, 38, 6, 1, false⟩, ⟨5319, 5447, 512, 38, 9, 1, false⟩,
   ⟨5447, 5575, 512, 38, 8, 1, false⟩, ⟨5575, 5703, 512, 38, 7, 1, false⟩,
   ⟨5703, 5831, 512, 37, 7, 1, false⟩, ⟨5831, 5959, 512, 37, 6, 1, false⟩,
   ⟨5959, 6087, 512, 37, 6, 1, false⟩, ⟨6087, 6215, 512, 37, 6, 1, false⟩,
   ⟨6215, 6343, 512, 36, 6, 1, false⟩, ⟨6343, 6471, 512, 36, 5, 1, false⟩,
   ⟨6471, 6599, 512, 36, 5, 1, false⟩, ⟨6599, 6727, 512, 36, 5, 1, false⟩,
   ⟨6727, 6855, 512, 35, 5, 1, false⟩, ⟨6855, 6983, 512, 35, 5, 1, false⟩,
   ⟨6983, 7239, 512, 35, 8, 1, false⟩, ⟨7239, 7495, 512, 34, 6, 1, false⟩,
   ⟨7495, 7751, 512, 34, 6, 1, false⟩, ⟨7751, 8007, 512, 33, 6, 1, false⟩,
   ⟨8007, 8263, 512, 33, 5, 1, false⟩, ⟨8263, 8519, 512, 32, 5, 1, false⟩,
   ⟨8519, 8775, 512, 32, 5, 1, false⟩, ⟨8775, 9031, 512, 31, 5, 1, false⟩,
   ⟨9031, 9287, 512, 31, 6, 0, false⟩, ⟨9287, 9543, 512, 30, 6, 0, false⟩,
   ⟨9543, 9799, 512, 30, 5, 0, false⟩, ⟨9799, 10055, 512, 29, 5, 0, false⟩,
   ⟨10055, 10567, 512, 29, 8, 1, false⟩, ⟨10567, 11079, 512, 28, 6, 1, false⟩,
   ⟨11079, 11591, 512, 27, 7, 0, false⟩, ⟨11591, 12103, 512, 26, 6, 0, false⟩,
   ⟨12103, 12615, 512, 25, 5, 0, false⟩, ⟨12615, 13127, 512, 24, 5, 0, false⟩,
   ⟨13127, 13639, 512, 23, 5, 0, false⟩, ⟨13639, 14151, 512, 22, 5, 0, false⟩,
   ⟨14151, 14663, 512, 21, 4, 0, false⟩, ⟨14663, 15175, 512, 20, 4, 0, false⟩]
def pcp098_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨15175, 15687, 512, 19, 4, 0, false⟩, ⟨15687, 16199, 512, 18, 4, 0, false⟩,
   ⟨16199, 16711, 512, 17, 4, 0, false⟩, ⟨16711, 17735, 512, 16, 7, 0, false⟩,
   ⟨17735, 18759, 512, 14, 6, 0, false⟩, ⟨18759, 19783, 512, 12, 5, 0, false⟩,
   ⟨19783, 20807, 512, 10, 5, 0, false⟩, ⟨20807, 21831, 512, 8, 5, 0, false⟩,
   ⟨21831, 22855, 512, 6, 4, 0, false⟩, ⟨45710, 47431, 1024, 4, 4, 0, false⟩,
   ⟨47431, 49152, 1024, 2, 2, 0, false⟩]
def pcp098_od3_s1_boxes : List OddFastBox :=
  pcp098_od3_s1_boxes_c0 ++ pcp098_od3_s1_boxes_c1 ++ pcp098_od3_s1_boxes_c2
private theorem pcp098_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      4071 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      2449 512 (pcp098_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_59 <|
  hr
private theorem pcp098_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      15175 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      4071 512 (pcp098_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_119 <|
  hr
private theorem pcp098_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      15175 512 pcp098_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od3_s1_130 <|
  checkOddSegFast_nil (by decide)
theorem pcp098_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 3 48 1 49152 1024
      2449 512 pcp098_od3_s1_boxes = true :=
  pcp098_od3_s1_ok_s0 <|
  pcp098_od3_s1_ok_s1 <|
  pcp098_od3_s1_ok_last

theorem pcp098_od3_s1 :
    OnRect 1024 1027 2460 2475 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp098_alpha 48 1 3
        2449 512 49152 1024) :=
  pcp098_oddSeg 3 2449 512 (by decide) 49152 1024 (by decide)
    pcp098_od3_s1_boxes rfl pcp098_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
