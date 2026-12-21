/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 3 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od3_s0_0 :
    pcp089_odBoxOk 3
      ⟨260, 261, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_1 :
    pcp089_odBoxOk 3
      ⟨261, 262, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_2 :
    pcp089_odBoxOk 3
      ⟨262, 263, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_3 :
    pcp089_odBoxOk 3
      ⟨263, 264, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_4 :
    pcp089_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_5 :
    pcp089_odBoxOk 3
      ⟨265, 266, 64, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_6 :
    pcp089_odBoxOk 3
      ⟨532, 533, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_7 :
    pcp089_odBoxOk 3
      ⟨533, 534, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp089_od3_s0_8 :
    pcp089_odBoxOk 3
      ⟨2136, 2137, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp089_od3_s0_boxes : List OddFastBox :=
  [⟨260, 261, 64, 44, 16, 5, true⟩, ⟨261, 262, 64, 44, 14, 5, true⟩,
   ⟨262, 263, 64, 44, 14, 5, true⟩, ⟨263, 264, 64, 44, 17, 4, true⟩,
   ⟨264, 265, 64, 44, 14, 5, true⟩, ⟨265, 266, 64, 44, 14, 5, true⟩,
   ⟨532, 533, 128, 44, 16, 4, true⟩, ⟨533, 534, 128, 44, 16, 5, true⟩,
   ⟨2136, 2137, 512, 50, 18, 5, true⟩]
theorem pcp089_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 3 48 1 2137 512 260 64 pcp089_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od3_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 3
        260 64 2137 512) :=
  pcp089_oddSeg 3 260 64 (by decide) 2137 512 (by decide)
    pcp089_od3_s0_boxes rfl pcp089_od3_s0_ok

theorem pcp089_od3_s1_0 :
    pcp089_odBoxOk 3
      ⟨2521, 2523, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_1 :
    pcp089_odBoxOk 3
      ⟨2523, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_2 :
    pcp089_odBoxOk 3
      ⟨2527, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_3 :
    pcp089_odBoxOk 3
      ⟨2535, 2551, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_4 :
    pcp089_odBoxOk 3
      ⟨2551, 2567, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_5 :
    pcp089_odBoxOk 3
      ⟨2567, 2583, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_6 :
    pcp089_odBoxOk 3
      ⟨2583, 2599, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_7 :
    pcp089_odBoxOk 3
      ⟨2599, 2631, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_8 :
    pcp089_odBoxOk 3
      ⟨2631, 2663, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_9 :
    pcp089_odBoxOk 3
      ⟨2663, 2695, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_10 :
    pcp089_odBoxOk 3
      ⟨2695, 2727, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_11 :
    pcp089_odBoxOk 3
      ⟨2727, 2759, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_12 :
    pcp089_odBoxOk 3
      ⟨2759, 2791, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_13 :
    pcp089_odBoxOk 3
      ⟨2791, 2823, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_14 :
    pcp089_odBoxOk 3
      ⟨2823, 2855, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_15 :
    pcp089_odBoxOk 3
      ⟨2855, 2887, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_16 :
    pcp089_odBoxOk 3
      ⟨2887, 2919, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_17 :
    pcp089_odBoxOk 3
      ⟨2919, 2951, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_18 :
    pcp089_odBoxOk 3
      ⟨2951, 2983, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_19 :
    pcp089_odBoxOk 3
      ⟨2983, 3015, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_20 :
    pcp089_odBoxOk 3
      ⟨3015, 3047, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_21 :
    pcp089_odBoxOk 3
      ⟨3047, 3111, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_22 :
    pcp089_odBoxOk 3
      ⟨3111, 3175, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_23 :
    pcp089_odBoxOk 3
      ⟨3175, 3239, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_24 :
    pcp089_odBoxOk 3
      ⟨3239, 3303, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_25 :
    pcp089_odBoxOk 3
      ⟨3303, 3367, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_26 :
    pcp089_odBoxOk 3
      ⟨3367, 3431, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_27 :
    pcp089_odBoxOk 3
      ⟨3431, 3495, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_28 :
    pcp089_odBoxOk 3
      ⟨3495, 3559, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_29 :
    pcp089_odBoxOk 3
      ⟨3559, 3623, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_30 :
    pcp089_odBoxOk 3
      ⟨3623, 3687, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_31 :
    pcp089_odBoxOk 3
      ⟨3687, 3751, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_32 :
    pcp089_odBoxOk 3
      ⟨3751, 3815, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_33 :
    pcp089_odBoxOk 3
      ⟨3815, 3879, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_34 :
    pcp089_odBoxOk 3
      ⟨3879, 3911, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_35 :
    pcp089_odBoxOk 3
      ⟨3911, 3943, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_36 :
    pcp089_odBoxOk 3
      ⟨3943, 3975, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_37 :
    pcp089_odBoxOk 3
      ⟨3975, 4007, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_38 :
    pcp089_odBoxOk 3
      ⟨4007, 4039, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_39 :
    pcp089_odBoxOk 3
      ⟨4039, 4071, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_40 :
    pcp089_odBoxOk 3
      ⟨4071, 4103, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_41 :
    pcp089_odBoxOk 3
      ⟨4103, 4135, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_42 :
    pcp089_odBoxOk 3
      ⟨4135, 4167, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_43 :
    pcp089_odBoxOk 3
      ⟨4167, 4199, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_44 :
    pcp089_odBoxOk 3
      ⟨4199, 4231, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_45 :
    pcp089_odBoxOk 3
      ⟨4231, 4263, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_46 :
    pcp089_odBoxOk 3
      ⟨4263, 4295, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_47 :
    pcp089_odBoxOk 3
      ⟨4295, 4327, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_48 :
    pcp089_odBoxOk 3
      ⟨4327, 4359, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_49 :
    pcp089_odBoxOk 3
      ⟨4359, 4391, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_50 :
    pcp089_odBoxOk 3
      ⟨4391, 4455, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_51 :
    pcp089_odBoxOk 3
      ⟨4455, 4519, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_52 :
    pcp089_odBoxOk 3
      ⟨4519, 4583, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_53 :
    pcp089_odBoxOk 3
      ⟨4583, 4647, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_54 :
    pcp089_odBoxOk 3
      ⟨4647, 4711, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_55 :
    pcp089_odBoxOk 3
      ⟨4711, 4775, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_56 :
    pcp089_odBoxOk 3
      ⟨4775, 4839, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_57 :
    pcp089_odBoxOk 3
      ⟨4839, 4903, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_58 :
    pcp089_odBoxOk 3
      ⟨4903, 4967, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_59 :
    pcp089_odBoxOk 3
      ⟨4967, 5031, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_60 :
    pcp089_odBoxOk 3
      ⟨5031, 5095, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_61 :
    pcp089_odBoxOk 3
      ⟨5095, 5159, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_62 :
    pcp089_odBoxOk 3
      ⟨5159, 5223, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_63 :
    pcp089_odBoxOk 3
      ⟨5223, 5287, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_64 :
    pcp089_odBoxOk 3
      ⟨5287, 5351, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_65 :
    pcp089_odBoxOk 3
      ⟨5351, 5479, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_66 :
    pcp089_odBoxOk 3
      ⟨5479, 5607, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_67 :
    pcp089_odBoxOk 3
      ⟨5607, 5735, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_68 :
    pcp089_odBoxOk 3
      ⟨5735, 5863, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_69 :
    pcp089_odBoxOk 3
      ⟨5863, 5991, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_70 :
    pcp089_odBoxOk 3
      ⟨5991, 6119, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_71 :
    pcp089_odBoxOk 3
      ⟨6119, 6247, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_72 :
    pcp089_odBoxOk 3
      ⟨6247, 6375, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_73 :
    pcp089_odBoxOk 3
      ⟨6375, 6503, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_74 :
    pcp089_odBoxOk 3
      ⟨6503, 6631, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_75 :
    pcp089_odBoxOk 3
      ⟨6631, 6759, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_76 :
    pcp089_odBoxOk 3
      ⟨6759, 6887, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_77 :
    pcp089_odBoxOk 3
      ⟨6887, 7015, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_78 :
    pcp089_odBoxOk 3
      ⟨7015, 7271, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_79 :
    pcp089_odBoxOk 3
      ⟨7271, 7527, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_80 :
    pcp089_odBoxOk 3
      ⟨7527, 7783, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_81 :
    pcp089_odBoxOk 3
      ⟨7783, 8039, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_82 :
    pcp089_odBoxOk 3
      ⟨8039, 8295, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_83 :
    pcp089_odBoxOk 3
      ⟨8295, 8551, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_84 :
    pcp089_odBoxOk 3
      ⟨8551, 8807, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_85 :
    pcp089_odBoxOk 3
      ⟨8807, 9063, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_86 :
    pcp089_odBoxOk 3
      ⟨9063, 9319, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_87 :
    pcp089_odBoxOk 3
      ⟨9319, 9575, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_88 :
    pcp089_odBoxOk 3
      ⟨9575, 9831, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_89 :
    pcp089_odBoxOk 3
      ⟨9831, 10087, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_90 :
    pcp089_odBoxOk 3
      ⟨10087, 10343, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_91 :
    pcp089_odBoxOk 3
      ⟨10343, 10599, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_92 :
    pcp089_odBoxOk 3
      ⟨10599, 11111, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_93 :
    pcp089_odBoxOk 3
      ⟨11111, 11623, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_94 :
    pcp089_odBoxOk 3
      ⟨11623, 12135, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_95 :
    pcp089_odBoxOk 3
      ⟨12135, 12647, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_96 :
    pcp089_odBoxOk 3
      ⟨12647, 13159, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_97 :
    pcp089_odBoxOk 3
      ⟨13159, 13671, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_98 :
    pcp089_odBoxOk 3
      ⟨13671, 14183, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_99 :
    pcp089_odBoxOk 3
      ⟨14183, 14695, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_100 :
    pcp089_odBoxOk 3
      ⟨14695, 15207, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_101 :
    pcp089_odBoxOk 3
      ⟨15207, 15719, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_102 :
    pcp089_odBoxOk 3
      ⟨15719, 16231, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_103 :
    pcp089_odBoxOk 3
      ⟨16231, 16743, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_104 :
    pcp089_odBoxOk 3
      ⟨16743, 17255, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_105 :
    pcp089_odBoxOk 3
      ⟨17255, 17767, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_106 :
    pcp089_odBoxOk 3
      ⟨17767, 18791, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_107 :
    pcp089_odBoxOk 3
      ⟨18791, 19815, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_108 :
    pcp089_odBoxOk 3
      ⟨19815, 20839, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_109 :
    pcp089_odBoxOk 3
      ⟨20839, 21863, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_110 :
    pcp089_odBoxOk 3
      ⟨21863, 22887, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_111 :
    pcp089_odBoxOk 3
      ⟨45774, 47463, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od3_s1_112 :
    pcp089_odBoxOk 3
      ⟨47463, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2521, 2523, 512, 50, 13, 1, false⟩, ⟨2523, 2527, 512, 44, 13, 1, false⟩,
   ⟨2527, 2535, 512, 44, 12, 1, false⟩, ⟨2535, 2551, 512, 44, 13, 1, false⟩,
   ⟨2551, 2567, 512, 44, 12, 1, false⟩, ⟨2567, 2583, 512, 43, 11, 1, false⟩,
   ⟨2583, 2599, 512, 43, 11, 1, false⟩, ⟨2599, 2631, 512, 43, 14, 1, false⟩,
   ⟨2631, 2663, 512, 43, 11, 1, false⟩, ⟨2663, 2695, 512, 43, 11, 1, false⟩,
   ⟨2695, 2727, 512, 43, 10, 1, false⟩, ⟨2727, 2759, 512, 43, 10, 1, false⟩,
   ⟨2759, 2791, 512, 43, 10, 1, false⟩, ⟨2791, 2823, 512, 43, 9, 1, false⟩,
   ⟨2823, 2855, 512, 43, 9, 1, false⟩, ⟨2855, 2887, 512, 43, 9, 1, false⟩,
   ⟨2887, 2919, 512, 43, 9, 1, false⟩, ⟨2919, 2951, 512, 43, 9, 1, false⟩,
   ⟨2951, 2983, 512, 43, 9, 1, false⟩, ⟨2983, 3015, 512, 43, 9, 1, false⟩,
   ⟨3015, 3047, 512, 43, 8, 1, false⟩, ⟨3047, 3111, 512, 43, 11, 1, false⟩,
   ⟨3111, 3175, 512, 42, 10, 1, false⟩, ⟨3175, 3239, 512, 42, 10, 1, false⟩,
   ⟨3239, 3303, 512, 42, 10, 1, false⟩, ⟨3303, 3367, 512, 42, 10, 1, false⟩,
   ⟨3367, 3431, 512, 42, 9, 1, false⟩, ⟨3431, 3495, 512, 42, 9, 1, false⟩,
   ⟨3495, 3559, 512, 42, 9, 1, false⟩, ⟨3559, 3623, 512, 42, 10, 1, false⟩,
   ⟨3623, 3687, 512, 41, 10, 1, false⟩, ⟨3687, 3751, 512, 41, 10, 1, false⟩,
   ⟨3751, 3815, 512, 41, 10, 1, false⟩, ⟨3815, 3879, 512, 41, 12, 1, false⟩,
   ⟨3879, 3911, 512, 41, 8, 1, false⟩, ⟨3911, 3943, 512, 41, 8, 1, false⟩,
   ⟨3943, 3975, 512, 41, 8, 1, false⟩, ⟨3975, 4007, 512, 41, 8, 1, false⟩,
   ⟨4007, 4039, 512, 41, 8, 1, false⟩, ⟨4039, 4071, 512, 41, 8, 1, false⟩,
   ⟨4071, 4103, 512, 41, 8, 1, false⟩, ⟨4103, 4135, 512, 40, 8, 1, false⟩,
   ⟨4135, 4167, 512, 40, 8, 1, false⟩, ⟨4167, 4199, 512, 40, 8, 1, false⟩,
   ⟨4199, 4231, 512, 40, 8, 1, false⟩, ⟨4231, 4263, 512, 40, 7, 1, false⟩,
   ⟨4263, 4295, 512, 40, 7, 1, false⟩, ⟨4295, 4327, 512, 40, 7, 1, false⟩,
   ⟨4327, 4359, 512, 40, 7, 1, false⟩, ⟨4359, 4391, 512, 40, 7, 1, false⟩,
   ⟨4391, 4455, 512, 40, 11, 1, false⟩, ⟨4455, 4519, 512, 40, 9, 1, false⟩,
   ⟨4519, 4583, 512, 40, 9, 1, false⟩, ⟨4583, 4647, 512, 40, 8, 1, false⟩,
   ⟨4647, 4711, 512, 39, 8, 1, false⟩, ⟨4711, 4775, 512, 39, 7, 1, false⟩,
   ⟨4775, 4839, 512, 39, 7, 1, false⟩, ⟨4839, 4903, 512, 39, 7, 1, false⟩,
   ⟨4903, 4967, 512, 39, 7, 1, false⟩, ⟨4967, 5031, 512, 39, 7, 1, false⟩]
def pcp089_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨5031, 5095, 512, 39, 7, 1, false⟩, ⟨5095, 5159, 512, 39, 6, 1, false⟩,
   ⟨5159, 5223, 512, 38, 6, 1, false⟩, ⟨5223, 5287, 512, 38, 6, 1, false⟩,
   ⟨5287, 5351, 512, 38, 6, 1, false⟩, ⟨5351, 5479, 512, 38, 10, 1, false⟩,
   ⟨5479, 5607, 512, 38, 7, 1, false⟩, ⟨5607, 5735, 512, 38, 7, 1, false⟩,
   ⟨5735, 5863, 512, 37, 7, 1, false⟩, ⟨5863, 5991, 512, 37, 6, 1, false⟩,
   ⟨5991, 6119, 512, 37, 6, 1, false⟩, ⟨6119, 6247, 512, 37, 5, 1, false⟩,
   ⟨6247, 6375, 512, 36, 5, 1, false⟩, ⟨6375, 6503, 512, 36, 5, 1, false⟩,
   ⟨6503, 6631, 512, 36, 5, 1, false⟩, ⟨6631, 6759, 512, 36, 5, 1, false⟩,
   ⟨6759, 6887, 512, 35, 5, 1, false⟩, ⟨6887, 7015, 512, 35, 5, 1, false⟩,
   ⟨7015, 7271, 512, 35, 8, 1, false⟩, ⟨7271, 7527, 512, 34, 6, 1, false⟩,
   ⟨7527, 7783, 512, 34, 6, 1, false⟩, ⟨7783, 8039, 512, 33, 5, 1, false⟩,
   ⟨8039, 8295, 512, 33, 5, 1, false⟩, ⟨8295, 8551, 512, 32, 5, 1, false⟩,
   ⟨8551, 8807, 512, 32, 5, 1, false⟩, ⟨8807, 9063, 512, 31, 5, 1, false⟩,
   ⟨9063, 9319, 512, 31, 5, 1, false⟩, ⟨9319, 9575, 512, 30, 7, 0, false⟩,
   ⟨9575, 9831, 512, 30, 5, 0, false⟩, ⟨9831, 10087, 512, 29, 5, 0, false⟩,
   ⟨10087, 10343, 512, 29, 5, 0, false⟩, ⟨10343, 10599, 512, 28, 5, 0, false⟩,
   ⟨10599, 11111, 512, 28, 7, 1, false⟩, ⟨11111, 11623, 512, 27, 6, 1, false⟩,
   ⟨11623, 12135, 512, 26, 7, 0, false⟩, ⟨12135, 12647, 512, 25, 5, 0, false⟩,
   ⟨12647, 13159, 512, 24, 5, 0, false⟩, ⟨13159, 13671, 512, 23, 5, 0, false⟩,
   ⟨13671, 14183, 512, 22, 5, 0, false⟩, ⟨14183, 14695, 512, 21, 5, 0, false⟩,
   ⟨14695, 15207, 512, 20, 4, 0, false⟩, ⟨15207, 15719, 512, 19, 4, 0, false⟩,
   ⟨15719, 16231, 512, 18, 4, 0, false⟩, ⟨16231, 16743, 512, 17, 4, 0, false⟩,
   ⟨16743, 17255, 512, 16, 4, 0, false⟩, ⟨17255, 17767, 512, 15, 4, 0, false⟩,
   ⟨17767, 18791, 512, 14, 6, 1, false⟩, ⟨18791, 19815, 512, 12, 6, 0, false⟩,
   ⟨19815, 20839, 512, 10, 5, 0, false⟩, ⟨20839, 21863, 512, 8, 5, 0, false⟩,
   ⟨21863, 22887, 512, 6, 4, 0, false⟩, ⟨45774, 47463, 1024, 4, 3, 0, false⟩,
   ⟨47463, 49152, 1024, 2, 2, 0, false⟩]
def pcp089_od3_s1_boxes : List OddFastBox :=
  pcp089_od3_s1_boxes_c0 ++ pcp089_od3_s1_boxes_c1
private theorem pcp089_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 3 48 1 49152 1024
      5031 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 3 48 1 49152 1024
      2521 512 (pcp089_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_59 <|
  hr
private theorem pcp089_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 3 48 1 49152 1024
      5031 512 pcp089_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od3_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp089_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 3 48 1 49152 1024
      2521 512 pcp089_od3_s1_boxes = true :=
  pcp089_od3_s1_ok_s0 <|
  pcp089_od3_s1_ok_last

theorem pcp089_od3_s1 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 3
        2521 512 49152 1024) :=
  pcp089_oddSeg 3 2521 512 (by decide) 49152 1024 (by decide)
    pcp089_od3_s1_boxes rfl pcp089_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
