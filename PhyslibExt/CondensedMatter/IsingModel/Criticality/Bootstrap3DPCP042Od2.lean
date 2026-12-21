/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 2 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od2_s0_0 :
    pcp042_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_1 :
    pcp042_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_2 :
    pcp042_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_3 :
    pcp042_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_4 :
    pcp042_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_5 :
    pcp042_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_6 :
    pcp042_odBoxOk 2
      ⟨108, 109, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_7 :
    pcp042_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_8 :
    pcp042_odBoxOk 2
      ⟨219, 220, 64, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od2_s0_9 :
    pcp042_odBoxOk 2
      ⟨1760, 1761, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp042_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 13, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 14, 1, true⟩,
   ⟨218, 219, 64, 45, 14, 1, true⟩, ⟨219, 220, 64, 45, 16, 4, true⟩,
   ⟨1760, 1761, 512, 51, 16, 4, true⟩]
theorem pcp042_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 2 48 1 1761 512 24 8 pcp042_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od2_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 2
        24 8 1761 512) :=
  pcp042_oddSeg 2 24 8 (by decide) 1761 512 (by decide)
    pcp042_od2_s0_boxes rfl pcp042_od2_s0_ok

theorem pcp042_od2_s1_0 :
    pcp042_odBoxOk 2
      ⟨2537, 2539, 512, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_1 :
    pcp042_odBoxOk 2
      ⟨2539, 2543, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_2 :
    pcp042_odBoxOk 2
      ⟨2543, 2551, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_3 :
    pcp042_odBoxOk 2
      ⟨2551, 2559, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_4 :
    pcp042_odBoxOk 2
      ⟨2559, 2575, 512, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_5 :
    pcp042_odBoxOk 2
      ⟨2575, 2591, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_6 :
    pcp042_odBoxOk 2
      ⟨2591, 2607, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_7 :
    pcp042_odBoxOk 2
      ⟨2607, 2623, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_8 :
    pcp042_odBoxOk 2
      ⟨2623, 2639, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_9 :
    pcp042_odBoxOk 2
      ⟨2639, 2655, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_10 :
    pcp042_odBoxOk 2
      ⟨2655, 2671, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_11 :
    pcp042_odBoxOk 2
      ⟨2671, 2687, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_12 :
    pcp042_odBoxOk 2
      ⟨2687, 2703, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_13 :
    pcp042_odBoxOk 2
      ⟨2703, 2735, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_14 :
    pcp042_odBoxOk 2
      ⟨2735, 2767, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_15 :
    pcp042_odBoxOk 2
      ⟨2767, 2799, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_16 :
    pcp042_odBoxOk 2
      ⟨2799, 2831, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_17 :
    pcp042_odBoxOk 2
      ⟨2831, 2863, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_18 :
    pcp042_odBoxOk 2
      ⟨2863, 2895, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_19 :
    pcp042_odBoxOk 2
      ⟨2895, 2927, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_20 :
    pcp042_odBoxOk 2
      ⟨2927, 2959, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_21 :
    pcp042_odBoxOk 2
      ⟨2959, 2991, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_22 :
    pcp042_odBoxOk 2
      ⟨2991, 3023, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_23 :
    pcp042_odBoxOk 2
      ⟨3023, 3055, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_24 :
    pcp042_odBoxOk 2
      ⟨3055, 3087, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_25 :
    pcp042_odBoxOk 2
      ⟨3087, 3119, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_26 :
    pcp042_odBoxOk 2
      ⟨3119, 3151, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_27 :
    pcp042_odBoxOk 2
      ⟨3151, 3183, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_28 :
    pcp042_odBoxOk 2
      ⟨3183, 3215, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_29 :
    pcp042_odBoxOk 2
      ⟨3215, 3247, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_30 :
    pcp042_odBoxOk 2
      ⟨3247, 3279, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_31 :
    pcp042_odBoxOk 2
      ⟨3279, 3311, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_32 :
    pcp042_odBoxOk 2
      ⟨3311, 3343, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_33 :
    pcp042_odBoxOk 2
      ⟨3343, 3375, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_34 :
    pcp042_odBoxOk 2
      ⟨3375, 3407, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_35 :
    pcp042_odBoxOk 2
      ⟨3407, 3439, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_36 :
    pcp042_odBoxOk 2
      ⟨3439, 3471, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_37 :
    pcp042_odBoxOk 2
      ⟨3471, 3503, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_38 :
    pcp042_odBoxOk 2
      ⟨3503, 3567, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_39 :
    pcp042_odBoxOk 2
      ⟨3567, 3631, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_40 :
    pcp042_odBoxOk 2
      ⟨3631, 3695, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_41 :
    pcp042_odBoxOk 2
      ⟨3695, 3759, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_42 :
    pcp042_odBoxOk 2
      ⟨3759, 3823, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_43 :
    pcp042_odBoxOk 2
      ⟨3823, 3887, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_44 :
    pcp042_odBoxOk 2
      ⟨3887, 3951, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_45 :
    pcp042_odBoxOk 2
      ⟨3951, 4015, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_46 :
    pcp042_odBoxOk 2
      ⟨4015, 4079, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_47 :
    pcp042_odBoxOk 2
      ⟨4079, 4143, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_48 :
    pcp042_odBoxOk 2
      ⟨4143, 4207, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_49 :
    pcp042_odBoxOk 2
      ⟨4207, 4271, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_50 :
    pcp042_odBoxOk 2
      ⟨4271, 4335, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_51 :
    pcp042_odBoxOk 2
      ⟨4335, 4399, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_52 :
    pcp042_odBoxOk 2
      ⟨4399, 4463, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_53 :
    pcp042_odBoxOk 2
      ⟨4463, 4527, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_54 :
    pcp042_odBoxOk 2
      ⟨4527, 4591, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_55 :
    pcp042_odBoxOk 2
      ⟨4591, 4655, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_56 :
    pcp042_odBoxOk 2
      ⟨4655, 4719, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_57 :
    pcp042_odBoxOk 2
      ⟨4719, 4783, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_58 :
    pcp042_odBoxOk 2
      ⟨4783, 4847, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_59 :
    pcp042_odBoxOk 2
      ⟨4847, 4911, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_60 :
    pcp042_odBoxOk 2
      ⟨4911, 4975, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_61 :
    pcp042_odBoxOk 2
      ⟨4975, 5039, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_62 :
    pcp042_odBoxOk 2
      ⟨5039, 5103, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_63 :
    pcp042_odBoxOk 2
      ⟨5103, 5167, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_64 :
    pcp042_odBoxOk 2
      ⟨5167, 5231, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_65 :
    pcp042_odBoxOk 2
      ⟨5231, 5359, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_66 :
    pcp042_odBoxOk 2
      ⟨5359, 5487, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_67 :
    pcp042_odBoxOk 2
      ⟨5487, 5615, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_68 :
    pcp042_odBoxOk 2
      ⟨5615, 5743, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_69 :
    pcp042_odBoxOk 2
      ⟨5743, 5871, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_70 :
    pcp042_odBoxOk 2
      ⟨5871, 5999, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_71 :
    pcp042_odBoxOk 2
      ⟨5999, 6127, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_72 :
    pcp042_odBoxOk 2
      ⟨6127, 6255, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_73 :
    pcp042_odBoxOk 2
      ⟨6255, 6383, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_74 :
    pcp042_odBoxOk 2
      ⟨6383, 6511, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_75 :
    pcp042_odBoxOk 2
      ⟨6511, 6639, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_76 :
    pcp042_odBoxOk 2
      ⟨6639, 6767, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_77 :
    pcp042_odBoxOk 2
      ⟨6767, 6895, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_78 :
    pcp042_odBoxOk 2
      ⟨6895, 7023, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_79 :
    pcp042_odBoxOk 2
      ⟨7023, 7279, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_80 :
    pcp042_odBoxOk 2
      ⟨7279, 7535, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_81 :
    pcp042_odBoxOk 2
      ⟨7535, 7791, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_82 :
    pcp042_odBoxOk 2
      ⟨7791, 8047, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_83 :
    pcp042_odBoxOk 2
      ⟨8047, 8303, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_84 :
    pcp042_odBoxOk 2
      ⟨8303, 8559, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_85 :
    pcp042_odBoxOk 2
      ⟨8559, 8815, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_86 :
    pcp042_odBoxOk 2
      ⟨8815, 9071, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_87 :
    pcp042_odBoxOk 2
      ⟨9071, 9327, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_88 :
    pcp042_odBoxOk 2
      ⟨9327, 9583, 512, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_89 :
    pcp042_odBoxOk 2
      ⟨9583, 9839, 512, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_90 :
    pcp042_odBoxOk 2
      ⟨9839, 10095, 512, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_91 :
    pcp042_odBoxOk 2
      ⟨10095, 10607, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_92 :
    pcp042_odBoxOk 2
      ⟨10607, 11119, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_93 :
    pcp042_odBoxOk 2
      ⟨11119, 11631, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_94 :
    pcp042_odBoxOk 2
      ⟨11631, 12143, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_95 :
    pcp042_odBoxOk 2
      ⟨12143, 12655, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_96 :
    pcp042_odBoxOk 2
      ⟨12655, 13167, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_97 :
    pcp042_odBoxOk 2
      ⟨13167, 13679, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_98 :
    pcp042_odBoxOk 2
      ⟨13679, 14191, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_99 :
    pcp042_odBoxOk 2
      ⟨14191, 14703, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_100 :
    pcp042_odBoxOk 2
      ⟨14703, 15215, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_101 :
    pcp042_odBoxOk 2
      ⟨15215, 15727, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_102 :
    pcp042_odBoxOk 2
      ⟨15727, 16239, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_103 :
    pcp042_odBoxOk 2
      ⟨16239, 17263, 512, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_104 :
    pcp042_odBoxOk 2
      ⟨17263, 18287, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_105 :
    pcp042_odBoxOk 2
      ⟨18287, 19311, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_106 :
    pcp042_odBoxOk 2
      ⟨19311, 20335, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_107 :
    pcp042_odBoxOk 2
      ⟨20335, 21359, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_108 :
    pcp042_odBoxOk 2
      ⟨21359, 22383, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_109 :
    pcp042_odBoxOk 2
      ⟨22383, 23407, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od2_s1_110 :
    pcp042_odBoxOk 2
      ⟨23407, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp042_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2537, 2539, 512, 50, 16, 2, false⟩, ⟨2539, 2543, 512, 44, 15, 1, false⟩,
   ⟨2543, 2551, 512, 44, 15, 1, false⟩, ⟨2551, 2559, 512, 44, 13, 1, false⟩,
   ⟨2559, 2575, 512, 44, 15, 2, false⟩, ⟨2575, 2591, 512, 43, 13, 1, false⟩,
   ⟨2591, 2607, 512, 43, 12, 1, false⟩, ⟨2607, 2623, 512, 43, 11, 1, false⟩,
   ⟨2623, 2639, 512, 43, 11, 1, false⟩, ⟨2639, 2655, 512, 43, 11, 1, false⟩,
   ⟨2655, 2671, 512, 43, 11, 1, false⟩, ⟨2671, 2687, 512, 43, 11, 1, false⟩,
   ⟨2687, 2703, 512, 43, 11, 1, false⟩, ⟨2703, 2735, 512, 43, 13, 1, false⟩,
   ⟨2735, 2767, 512, 43, 11, 1, false⟩, ⟨2767, 2799, 512, 43, 11, 1, false⟩,
   ⟨2799, 2831, 512, 43, 11, 1, false⟩, ⟨2831, 2863, 512, 43, 10, 1, false⟩,
   ⟨2863, 2895, 512, 43, 10, 1, false⟩, ⟨2895, 2927, 512, 43, 10, 1, false⟩,
   ⟨2927, 2959, 512, 43, 10, 1, false⟩, ⟨2959, 2991, 512, 43, 9, 1, false⟩,
   ⟨2991, 3023, 512, 43, 9, 1, false⟩, ⟨3023, 3055, 512, 43, 9, 1, false⟩,
   ⟨3055, 3087, 512, 43, 9, 1, false⟩, ⟨3087, 3119, 512, 42, 9, 1, false⟩,
   ⟨3119, 3151, 512, 42, 9, 1, false⟩, ⟨3151, 3183, 512, 42, 9, 1, false⟩,
   ⟨3183, 3215, 512, 42, 9, 1, false⟩, ⟨3215, 3247, 512, 42, 9, 1, false⟩,
   ⟨3247, 3279, 512, 42, 9, 1, false⟩, ⟨3279, 3311, 512, 42, 9, 1, false⟩,
   ⟨3311, 3343, 512, 42, 9, 1, false⟩, ⟨3343, 3375, 512, 42, 8, 1, false⟩,
   ⟨3375, 3407, 512, 42, 8, 1, false⟩, ⟨3407, 3439, 512, 42, 8, 1, false⟩,
   ⟨3439, 3471, 512, 42, 8, 1, false⟩, ⟨3471, 3503, 512, 42, 8, 1, false⟩,
   ⟨3503, 3567, 512, 42, 11, 1, false⟩, ⟨3567, 3631, 512, 42, 11, 1, false⟩,
   ⟨3631, 3695, 512, 41, 10, 1, false⟩, ⟨3695, 3759, 512, 41, 9, 1, false⟩,
   ⟨3759, 3823, 512, 41, 9, 1, false⟩, ⟨3823, 3887, 512, 41, 9, 1, false⟩,
   ⟨3887, 3951, 512, 41, 9, 1, false⟩, ⟨3951, 4015, 512, 41, 9, 1, false⟩,
   ⟨4015, 4079, 512, 41, 9, 1, false⟩, ⟨4079, 4143, 512, 41, 8, 1, false⟩,
   ⟨4143, 4207, 512, 40, 8, 1, false⟩, ⟨4207, 4271, 512, 40, 8, 1, false⟩,
   ⟨4271, 4335, 512, 40, 8, 1, false⟩, ⟨4335, 4399, 512, 40, 7, 1, false⟩,
   ⟨4399, 4463, 512, 40, 7, 1, false⟩, ⟨4463, 4527, 512, 40, 7, 1, false⟩,
   ⟨4527, 4591, 512, 40, 7, 1, false⟩, ⟨4591, 4655, 512, 40, 7, 1, false⟩,
   ⟨4655, 4719, 512, 39, 7, 1, false⟩, ⟨4719, 4783, 512, 39, 7, 1, false⟩,
   ⟨4783, 4847, 512, 39, 7, 1, false⟩, ⟨4847, 4911, 512, 39, 7, 1, false⟩]
def pcp042_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4911, 4975, 512, 39, 7, 1, false⟩, ⟨4975, 5039, 512, 39, 6, 1, false⟩,
   ⟨5039, 5103, 512, 39, 6, 1, false⟩, ⟨5103, 5167, 512, 39, 6, 1, false⟩,
   ⟨5167, 5231, 512, 38, 6, 1, false⟩, ⟨5231, 5359, 512, 38, 9, 1, false⟩,
   ⟨5359, 5487, 512, 38, 7, 1, false⟩, ⟨5487, 5615, 512, 38, 7, 1, false⟩,
   ⟨5615, 5743, 512, 38, 7, 1, false⟩, ⟨5743, 5871, 512, 37, 7, 1, false⟩,
   ⟨5871, 5999, 512, 37, 6, 1, false⟩, ⟨5999, 6127, 512, 37, 6, 1, false⟩,
   ⟨6127, 6255, 512, 37, 5, 1, false⟩, ⟨6255, 6383, 512, 36, 5, 1, false⟩,
   ⟨6383, 6511, 512, 36, 5, 1, false⟩, ⟨6511, 6639, 512, 36, 5, 1, false⟩,
   ⟨6639, 6767, 512, 36, 5, 1, false⟩, ⟨6767, 6895, 512, 35, 5, 1, false⟩,
   ⟨6895, 7023, 512, 35, 5, 1, false⟩, ⟨7023, 7279, 512, 35, 7, 1, false⟩,
   ⟨7279, 7535, 512, 34, 6, 1, false⟩, ⟨7535, 7791, 512, 34, 6, 1, false⟩,
   ⟨7791, 8047, 512, 33, 5, 1, false⟩, ⟨8047, 8303, 512, 33, 5, 1, false⟩,
   ⟨8303, 8559, 512, 32, 5, 1, false⟩, ⟨8559, 8815, 512, 32, 5, 1, false⟩,
   ⟨8815, 9071, 512, 31, 5, 1, false⟩, ⟨9071, 9327, 512, 31, 5, 1, false⟩,
   ⟨9327, 9583, 512, 30, 4, 1, false⟩, ⟨9583, 9839, 512, 30, 4, 1, false⟩,
   ⟨9839, 10095, 512, 29, 4, 1, false⟩, ⟨10095, 10607, 512, 29, 7, 1, false⟩,
   ⟨10607, 11119, 512, 28, 5, 1, false⟩, ⟨11119, 11631, 512, 27, 5, 1, false⟩,
   ⟨11631, 12143, 512, 26, 7, 0, false⟩, ⟨12143, 12655, 512, 25, 5, 0, false⟩,
   ⟨12655, 13167, 512, 24, 5, 0, false⟩, ⟨13167, 13679, 512, 23, 5, 0, false⟩,
   ⟨13679, 14191, 512, 22, 5, 0, false⟩, ⟨14191, 14703, 512, 21, 4, 0, false⟩,
   ⟨14703, 15215, 512, 20, 4, 0, false⟩, ⟨15215, 15727, 512, 19, 4, 0, false⟩,
   ⟨15727, 16239, 512, 18, 4, 0, false⟩, ⟨16239, 17263, 512, 17, 6, 1, false⟩,
   ⟨17263, 18287, 512, 15, 5, 0, false⟩, ⟨18287, 19311, 512, 13, 5, 0, false⟩,
   ⟨19311, 20335, 512, 11, 5, 0, false⟩, ⟨20335, 21359, 512, 9, 5, 0, false⟩,
   ⟨21359, 22383, 512, 7, 4, 0, false⟩, ⟨22383, 23407, 512, 5, 4, 0, false⟩,
   ⟨23407, 24576, 512, 3, 3, 0, false⟩]
def pcp042_od2_s1_boxes : List OddFastBox :=
  pcp042_od2_s1_boxes_c0 ++ pcp042_od2_s1_boxes_c1
private theorem pcp042_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 2 48 1 24576 512
      4911 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 2 48 1 24576 512
      2537 512 (pcp042_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_59 <|
  hr
private theorem pcp042_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 2 48 1 24576 512
      4911 512 pcp042_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od2_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp042_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 2 48 1 24576 512
      2537 512 pcp042_od2_s1_boxes = true :=
  pcp042_od2_s1_ok_s0 <|
  pcp042_od2_s1_ok_last

theorem pcp042_od2_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 2
        2537 512 24576 512) :=
  pcp042_oddSeg 2 2537 512 (by decide) 24576 512 (by decide)
    pcp042_od2_s1_boxes rfl pcp042_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
