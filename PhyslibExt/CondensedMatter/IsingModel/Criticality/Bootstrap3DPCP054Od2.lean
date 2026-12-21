/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP054Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp054_od2_s0_0 :
    pcp054_odBoxOk 2
      ⟨24, 25, 8, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_1 :
    pcp054_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_2 :
    pcp054_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_3 :
    pcp054_odBoxOk 2
      ⟨52, 53, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_4 :
    pcp054_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_5 :
    pcp054_odBoxOk 2
      ⟨214, 215, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_6 :
    pcp054_odBoxOk 2
      ⟨215, 216, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp054_od2_s0_7 :
    pcp054_odBoxOk 2
      ⟨1728, 1729, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp054_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 15, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 16, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨214, 215, 64, 45, 12, 1, true⟩, ⟨215, 216, 64, 45, 15, 4, true⟩,
   ⟨1728, 1729, 512, 51, 15, 4, true⟩]
theorem pcp054_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 1729 512 24 8 pcp054_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od2_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 2
        24 8 1729 512) :=
  pcp054_oddSeg 2 24 8 (by decide) 1729 512 (by decide)
    pcp054_od2_s0_boxes rfl pcp054_od2_s0_ok

theorem pcp054_od2_s1_0 :
    pcp054_odBoxOk 2
      ⟨2385, 2387, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_1 :
    pcp054_odBoxOk 2
      ⟨2387, 2391, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_2 :
    pcp054_odBoxOk 2
      ⟨2391, 2399, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_3 :
    pcp054_odBoxOk 2
      ⟨2399, 2407, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_4 :
    pcp054_odBoxOk 2
      ⟨2407, 2415, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_5 :
    pcp054_odBoxOk 2
      ⟨2415, 2431, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_6 :
    pcp054_odBoxOk 2
      ⟨2431, 2447, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_7 :
    pcp054_odBoxOk 2
      ⟨2447, 2463, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_8 :
    pcp054_odBoxOk 2
      ⟨2463, 2479, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_9 :
    pcp054_odBoxOk 2
      ⟨2479, 2495, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_10 :
    pcp054_odBoxOk 2
      ⟨2495, 2511, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_11 :
    pcp054_odBoxOk 2
      ⟨2511, 2527, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_12 :
    pcp054_odBoxOk 2
      ⟨2527, 2543, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_13 :
    pcp054_odBoxOk 2
      ⟨2543, 2559, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_14 :
    pcp054_odBoxOk 2
      ⟨2559, 2575, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_15 :
    pcp054_odBoxOk 2
      ⟨2575, 2607, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_16 :
    pcp054_odBoxOk 2
      ⟨2607, 2639, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_17 :
    pcp054_odBoxOk 2
      ⟨2639, 2671, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_18 :
    pcp054_odBoxOk 2
      ⟨2671, 2703, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_19 :
    pcp054_odBoxOk 2
      ⟨2703, 2735, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_20 :
    pcp054_odBoxOk 2
      ⟨2735, 2767, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_21 :
    pcp054_odBoxOk 2
      ⟨2767, 2799, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_22 :
    pcp054_odBoxOk 2
      ⟨2799, 2831, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_23 :
    pcp054_odBoxOk 2
      ⟨2831, 2863, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_24 :
    pcp054_odBoxOk 2
      ⟨2863, 2895, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_25 :
    pcp054_odBoxOk 2
      ⟨2895, 2927, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_26 :
    pcp054_odBoxOk 2
      ⟨2927, 2959, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_27 :
    pcp054_odBoxOk 2
      ⟨2959, 2991, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_28 :
    pcp054_odBoxOk 2
      ⟨2991, 3023, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_29 :
    pcp054_odBoxOk 2
      ⟨3023, 3055, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_30 :
    pcp054_odBoxOk 2
      ⟨3055, 3087, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_31 :
    pcp054_odBoxOk 2
      ⟨3087, 3119, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_32 :
    pcp054_odBoxOk 2
      ⟨3119, 3151, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_33 :
    pcp054_odBoxOk 2
      ⟨3151, 3183, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_34 :
    pcp054_odBoxOk 2
      ⟨3183, 3215, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_35 :
    pcp054_odBoxOk 2
      ⟨3215, 3247, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_36 :
    pcp054_odBoxOk 2
      ⟨3247, 3279, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_37 :
    pcp054_odBoxOk 2
      ⟨3279, 3311, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_38 :
    pcp054_odBoxOk 2
      ⟨3311, 3343, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_39 :
    pcp054_odBoxOk 2
      ⟨3343, 3375, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_40 :
    pcp054_odBoxOk 2
      ⟨3375, 3407, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_41 :
    pcp054_odBoxOk 2
      ⟨3407, 3439, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_42 :
    pcp054_odBoxOk 2
      ⟨3439, 3471, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_43 :
    pcp054_odBoxOk 2
      ⟨3471, 3503, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_44 :
    pcp054_odBoxOk 2
      ⟨3503, 3535, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_45 :
    pcp054_odBoxOk 2
      ⟨3535, 3567, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_46 :
    pcp054_odBoxOk 2
      ⟨3567, 3599, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_47 :
    pcp054_odBoxOk 2
      ⟨3599, 3631, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_48 :
    pcp054_odBoxOk 2
      ⟨3631, 3663, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_49 :
    pcp054_odBoxOk 2
      ⟨3663, 3695, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_50 :
    pcp054_odBoxOk 2
      ⟨3695, 3727, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_51 :
    pcp054_odBoxOk 2
      ⟨3727, 3759, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_52 :
    pcp054_odBoxOk 2
      ⟨3759, 3791, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_53 :
    pcp054_odBoxOk 2
      ⟨3791, 3823, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_54 :
    pcp054_odBoxOk 2
      ⟨3823, 3887, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_55 :
    pcp054_odBoxOk 2
      ⟨3887, 3951, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_56 :
    pcp054_odBoxOk 2
      ⟨3951, 4015, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_57 :
    pcp054_odBoxOk 2
      ⟨4015, 4079, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_58 :
    pcp054_odBoxOk 2
      ⟨4079, 4143, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_59 :
    pcp054_odBoxOk 2
      ⟨4143, 4207, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_60 :
    pcp054_odBoxOk 2
      ⟨4207, 4271, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_61 :
    pcp054_odBoxOk 2
      ⟨4271, 4335, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_62 :
    pcp054_odBoxOk 2
      ⟨4335, 4399, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_63 :
    pcp054_odBoxOk 2
      ⟨4399, 4463, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_64 :
    pcp054_odBoxOk 2
      ⟨4463, 4527, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_65 :
    pcp054_odBoxOk 2
      ⟨4527, 4591, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_66 :
    pcp054_odBoxOk 2
      ⟨4591, 4655, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_67 :
    pcp054_odBoxOk 2
      ⟨4655, 4719, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_68 :
    pcp054_odBoxOk 2
      ⟨4719, 4783, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_69 :
    pcp054_odBoxOk 2
      ⟨4783, 4847, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_70 :
    pcp054_odBoxOk 2
      ⟨4847, 4911, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_71 :
    pcp054_odBoxOk 2
      ⟨4911, 4975, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_72 :
    pcp054_odBoxOk 2
      ⟨4975, 5039, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_73 :
    pcp054_odBoxOk 2
      ⟨5039, 5103, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_74 :
    pcp054_odBoxOk 2
      ⟨5103, 5167, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_75 :
    pcp054_odBoxOk 2
      ⟨5167, 5231, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_76 :
    pcp054_odBoxOk 2
      ⟨5231, 5359, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_77 :
    pcp054_odBoxOk 2
      ⟨5359, 5487, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_78 :
    pcp054_odBoxOk 2
      ⟨5487, 5615, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_79 :
    pcp054_odBoxOk 2
      ⟨5615, 5743, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_80 :
    pcp054_odBoxOk 2
      ⟨5743, 5871, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_81 :
    pcp054_odBoxOk 2
      ⟨5871, 5999, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_82 :
    pcp054_odBoxOk 2
      ⟨5999, 6127, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_83 :
    pcp054_odBoxOk 2
      ⟨6127, 6255, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_84 :
    pcp054_odBoxOk 2
      ⟨6255, 6383, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_85 :
    pcp054_odBoxOk 2
      ⟨6383, 6511, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_86 :
    pcp054_odBoxOk 2
      ⟨6511, 6639, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_87 :
    pcp054_odBoxOk 2
      ⟨6639, 6767, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_88 :
    pcp054_odBoxOk 2
      ⟨6767, 6895, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_89 :
    pcp054_odBoxOk 2
      ⟨6895, 7023, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_90 :
    pcp054_odBoxOk 2
      ⟨7023, 7151, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_91 :
    pcp054_odBoxOk 2
      ⟨7151, 7407, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_92 :
    pcp054_odBoxOk 2
      ⟨7407, 7663, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_93 :
    pcp054_odBoxOk 2
      ⟨7663, 7919, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_94 :
    pcp054_odBoxOk 2
      ⟨7919, 8175, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_95 :
    pcp054_odBoxOk 2
      ⟨8175, 8431, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_96 :
    pcp054_odBoxOk 2
      ⟨8431, 8687, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_97 :
    pcp054_odBoxOk 2
      ⟨8687, 8943, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_98 :
    pcp054_odBoxOk 2
      ⟨8943, 9199, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_99 :
    pcp054_odBoxOk 2
      ⟨9199, 9455, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_100 :
    pcp054_odBoxOk 2
      ⟨9455, 9711, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_101 :
    pcp054_odBoxOk 2
      ⟨9711, 9967, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_102 :
    pcp054_odBoxOk 2
      ⟨9967, 10223, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_103 :
    pcp054_odBoxOk 2
      ⟨10223, 10479, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_104 :
    pcp054_odBoxOk 2
      ⟨10479, 10991, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_105 :
    pcp054_odBoxOk 2
      ⟨10991, 11503, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_106 :
    pcp054_odBoxOk 2
      ⟨11503, 12015, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_107 :
    pcp054_odBoxOk 2
      ⟨12015, 12527, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_108 :
    pcp054_odBoxOk 2
      ⟨12527, 13039, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_109 :
    pcp054_odBoxOk 2
      ⟨13039, 13551, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_110 :
    pcp054_odBoxOk 2
      ⟨13551, 14063, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_111 :
    pcp054_odBoxOk 2
      ⟨14063, 14575, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_112 :
    pcp054_odBoxOk 2
      ⟨14575, 15087, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_113 :
    pcp054_odBoxOk 2
      ⟨15087, 15599, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_114 :
    pcp054_odBoxOk 2
      ⟨15599, 16111, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_115 :
    pcp054_odBoxOk 2
      ⟨16111, 16623, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_116 :
    pcp054_odBoxOk 2
      ⟨16623, 17135, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_117 :
    pcp054_odBoxOk 2
      ⟨17135, 18159, 512, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_118 :
    pcp054_odBoxOk 2
      ⟨18159, 19183, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_119 :
    pcp054_odBoxOk 2
      ⟨19183, 20207, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_120 :
    pcp054_odBoxOk 2
      ⟨20207, 21231, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_121 :
    pcp054_odBoxOk 2
      ⟨21231, 22255, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_122 :
    pcp054_odBoxOk 2
      ⟨22255, 23279, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od2_s1_123 :
    pcp054_odBoxOk 2
      ⟨23279, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp054_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2385, 2387, 512, 50, 13, 1, false⟩, ⟨2387, 2391, 512, 44, 13, 1, false⟩,
   ⟨2391, 2399, 512, 44, 13, 1, false⟩, ⟨2399, 2407, 512, 44, 12, 1, false⟩,
   ⟨2407, 2415, 512, 44, 12, 1, false⟩, ⟨2415, 2431, 512, 44, 13, 1, false⟩,
   ⟨2431, 2447, 512, 44, 12, 1, false⟩, ⟨2447, 2463, 512, 44, 11, 1, false⟩,
   ⟨2463, 2479, 512, 44, 11, 1, false⟩, ⟨2479, 2495, 512, 44, 11, 1, false⟩,
   ⟨2495, 2511, 512, 44, 11, 1, false⟩, ⟨2511, 2527, 512, 44, 10, 1, false⟩,
   ⟨2527, 2543, 512, 44, 10, 1, false⟩, ⟨2543, 2559, 512, 44, 10, 1, false⟩,
   ⟨2559, 2575, 512, 44, 10, 1, false⟩, ⟨2575, 2607, 512, 43, 13, 1, false⟩,
   ⟨2607, 2639, 512, 43, 11, 1, false⟩, ⟨2639, 2671, 512, 43, 11, 1, false⟩,
   ⟨2671, 2703, 512, 43, 10, 1, false⟩, ⟨2703, 2735, 512, 43, 10, 1, false⟩,
   ⟨2735, 2767, 512, 43, 9, 1, false⟩, ⟨2767, 2799, 512, 43, 9, 1, false⟩,
   ⟨2799, 2831, 512, 43, 9, 1, false⟩, ⟨2831, 2863, 512, 43, 9, 1, false⟩,
   ⟨2863, 2895, 512, 43, 9, 1, false⟩, ⟨2895, 2927, 512, 43, 9, 1, false⟩,
   ⟨2927, 2959, 512, 43, 9, 1, false⟩, ⟨2959, 2991, 512, 43, 9, 1, false⟩,
   ⟨2991, 3023, 512, 43, 9, 1, false⟩, ⟨3023, 3055, 512, 43, 9, 1, false⟩,
   ⟨3055, 3087, 512, 43, 9, 1, false⟩, ⟨3087, 3119, 512, 42, 9, 1, false⟩,
   ⟨3119, 3151, 512, 42, 9, 1, false⟩, ⟨3151, 3183, 512, 42, 8, 1, false⟩,
   ⟨3183, 3215, 512, 42, 8, 1, false⟩, ⟨3215, 3247, 512, 42, 8, 1, false⟩,
   ⟨3247, 3279, 512, 42, 8, 1, false⟩, ⟨3279, 3311, 512, 42, 8, 1, false⟩,
   ⟨3311, 3343, 512, 42, 8, 1, false⟩, ⟨3343, 3375, 512, 42, 8, 1, false⟩,
   ⟨3375, 3407, 512, 42, 8, 1, false⟩, ⟨3407, 3439, 512, 42, 8, 1, false⟩,
   ⟨3439, 3471, 512, 42, 8, 1, false⟩, ⟨3471, 3503, 512, 42, 8, 1, false⟩,
   ⟨3503, 3535, 512, 42, 7, 1, false⟩, ⟨3535, 3567, 512, 42, 7, 1, false⟩,
   ⟨3567, 3599, 512, 42, 7, 1, false⟩, ⟨3599, 3631, 512, 41, 7, 1, false⟩,
   ⟨3631, 3663, 512, 41, 7, 1, false⟩, ⟨3663, 3695, 512, 41, 7, 1, false⟩,
   ⟨3695, 3727, 512, 41, 7, 1, false⟩, ⟨3727, 3759, 512, 41, 7, 1, false⟩,
   ⟨3759, 3791, 512, 41, 7, 1, false⟩, ⟨3791, 3823, 512, 41, 7, 1, false⟩,
   ⟨3823, 3887, 512, 41, 11, 1, false⟩, ⟨3887, 3951, 512, 41, 10, 1, false⟩,
   ⟨3951, 4015, 512, 41, 9, 1, false⟩, ⟨4015, 4079, 512, 41, 9, 1, false⟩,
   ⟨4079, 4143, 512, 41, 9, 1, false⟩, ⟨4143, 4207, 512, 40, 8, 1, false⟩]
def pcp054_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4207, 4271, 512, 40, 8, 1, false⟩, ⟨4271, 4335, 512, 40, 7, 1, false⟩,
   ⟨4335, 4399, 512, 40, 7, 1, false⟩, ⟨4399, 4463, 512, 40, 7, 1, false⟩,
   ⟨4463, 4527, 512, 40, 7, 1, false⟩, ⟨4527, 4591, 512, 40, 7, 1, false⟩,
   ⟨4591, 4655, 512, 40, 7, 1, false⟩, ⟨4655, 4719, 512, 39, 7, 1, false⟩,
   ⟨4719, 4783, 512, 39, 7, 1, false⟩, ⟨4783, 4847, 512, 39, 7, 1, false⟩,
   ⟨4847, 4911, 512, 39, 6, 1, false⟩, ⟨4911, 4975, 512, 39, 6, 1, false⟩,
   ⟨4975, 5039, 512, 39, 6, 1, false⟩, ⟨5039, 5103, 512, 39, 6, 1, false⟩,
   ⟨5103, 5167, 512, 39, 6, 1, false⟩, ⟨5167, 5231, 512, 38, 5, 1, false⟩,
   ⟨5231, 5359, 512, 38, 8, 1, false⟩, ⟨5359, 5487, 512, 38, 7, 1, false⟩,
   ⟨5487, 5615, 512, 38, 7, 1, false⟩, ⟨5615, 5743, 512, 38, 7, 1, false⟩,
   ⟨5743, 5871, 512, 37, 6, 1, false⟩, ⟨5871, 5999, 512, 37, 6, 1, false⟩,
   ⟨5999, 6127, 512, 37, 5, 1, false⟩, ⟨6127, 6255, 512, 37, 5, 1, false⟩,
   ⟨6255, 6383, 512, 36, 5, 1, false⟩, ⟨6383, 6511, 512, 36, 5, 1, false⟩,
   ⟨6511, 6639, 512, 36, 5, 1, false⟩, ⟨6639, 6767, 512, 36, 5, 1, false⟩,
   ⟨6767, 6895, 512, 35, 5, 1, false⟩, ⟨6895, 7023, 512, 35, 5, 1, false⟩,
   ⟨7023, 7151, 512, 35, 5, 1, false⟩, ⟨7151, 7407, 512, 35, 7, 1, false⟩,
   ⟨7407, 7663, 512, 34, 6, 1, false⟩, ⟨7663, 7919, 512, 34, 6, 1, false⟩,
   ⟨7919, 8175, 512, 33, 5, 1, false⟩, ⟨8175, 8431, 512, 33, 5, 1, false⟩,
   ⟨8431, 8687, 512, 32, 5, 1, false⟩, ⟨8687, 8943, 512, 32, 5, 1, false⟩,
   ⟨8943, 9199, 512, 31, 5, 1, false⟩, ⟨9199, 9455, 512, 31, 6, 0, false⟩,
   ⟨9455, 9711, 512, 30, 5, 0, false⟩, ⟨9711, 9967, 512, 30, 5, 0, false⟩,
   ⟨9967, 10223, 512, 29, 5, 0, false⟩, ⟨10223, 10479, 512, 29, 5, 0, false⟩,
   ⟨10479, 10991, 512, 28, 7, 1, false⟩, ⟨10991, 11503, 512, 27, 6, 1, false⟩,
   ⟨11503, 12015, 512, 26, 6, 0, false⟩, ⟨12015, 12527, 512, 25, 5, 0, false⟩,
   ⟨12527, 13039, 512, 24, 5, 0, false⟩, ⟨13039, 13551, 512, 23, 5, 0, false⟩,
   ⟨13551, 14063, 512, 22, 5, 0, false⟩, ⟨14063, 14575, 512, 21, 5, 0, false⟩,
   ⟨14575, 15087, 512, 20, 4, 0, false⟩, ⟨15087, 15599, 512, 19, 4, 0, false⟩,
   ⟨15599, 16111, 512, 18, 4, 0, false⟩, ⟨16111, 16623, 512, 17, 4, 0, false⟩,
   ⟨16623, 17135, 512, 16, 4, 0, false⟩, ⟨17135, 18159, 512, 15, 7, 0, false⟩,
   ⟨18159, 19183, 512, 13, 5, 0, false⟩, ⟨19183, 20207, 512, 11, 5, 0, false⟩]
def pcp054_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨20207, 21231, 512, 9, 5, 0, false⟩, ⟨21231, 22255, 512, 7, 5, 0, false⟩,
   ⟨22255, 23279, 512, 5, 4, 0, false⟩, ⟨23279, 24576, 512, 3, 3, 0, false⟩]
def pcp054_od2_s1_boxes : List OddFastBox :=
  pcp054_od2_s1_boxes_c0 ++ pcp054_od2_s1_boxes_c1 ++ pcp054_od2_s1_boxes_c2
private theorem pcp054_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      4207 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      2385 512 (pcp054_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_59 <|
  hr
private theorem pcp054_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      20207 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      4207 512 (pcp054_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_119 <|
  hr
private theorem pcp054_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      20207 512 pcp054_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od2_s1_123 <|
  checkOddSegFast_nil (by decide)
theorem pcp054_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 2 48 1 24576 512
      2385 512 pcp054_od2_s1_boxes = true :=
  pcp054_od2_s1_ok_s0 <|
  pcp054_od2_s1_ok_s1 <|
  pcp054_od2_s1_ok_last

theorem pcp054_od2_s1 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 2
        2385 512 24576 512) :=
  pcp054_oddSeg 2 2385 512 (by decide) 24576 512 (by decide)
    pcp054_od2_s1_boxes rfl pcp054_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
