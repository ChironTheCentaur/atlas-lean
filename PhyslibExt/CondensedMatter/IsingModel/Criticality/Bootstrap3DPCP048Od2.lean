/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP048Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[133/100,67/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp048_od2_s0_0 :
    pcp048_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_1 :
    pcp048_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_2 :
    pcp048_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_3 :
    pcp048_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_4 :
    pcp048_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_5 :
    pcp048_odBoxOk 2
      ⟨414, 415, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_6 :
    pcp048_odBoxOk 2
      ⟨830, 831, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp048_od2_s0_7 :
    pcp048_odBoxOk 2
      ⟨1662, 1663, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp048_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨414, 415, 128, 45, 14, 1, true⟩, ⟨830, 831, 256, 51, 14, 4, true⟩,
   ⟨1662, 1663, 512, 51, 16, 4, true⟩]
theorem pcp048_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 1663 512 48 16 pcp048_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp048_od2_s0 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 2
        48 16 1663 512) :=
  pcp048_oddSeg 2 48 16 (by decide) 1663 512 (by decide)
    pcp048_od2_s0_boxes rfl pcp048_od2_s0_ok

theorem pcp048_od2_s1_0 :
    pcp048_odBoxOk 2
      ⟨2743, 2745, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_1 :
    pcp048_odBoxOk 2
      ⟨2745, 2749, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_2 :
    pcp048_odBoxOk 2
      ⟨2749, 2757, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_3 :
    pcp048_odBoxOk 2
      ⟨2757, 2765, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_4 :
    pcp048_odBoxOk 2
      ⟨2765, 2781, 512, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_5 :
    pcp048_odBoxOk 2
      ⟨2781, 2797, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_6 :
    pcp048_odBoxOk 2
      ⟨2797, 2813, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_7 :
    pcp048_odBoxOk 2
      ⟨2813, 2829, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_8 :
    pcp048_odBoxOk 2
      ⟨2829, 2845, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_9 :
    pcp048_odBoxOk 2
      ⟨2845, 2861, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_10 :
    pcp048_odBoxOk 2
      ⟨2861, 2877, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_11 :
    pcp048_odBoxOk 2
      ⟨2877, 2893, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_12 :
    pcp048_odBoxOk 2
      ⟨2893, 2909, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_13 :
    pcp048_odBoxOk 2
      ⟨2909, 2925, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_14 :
    pcp048_odBoxOk 2
      ⟨2925, 2941, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_15 :
    pcp048_odBoxOk 2
      ⟨2941, 2957, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_16 :
    pcp048_odBoxOk 2
      ⟨2957, 2989, 512, 43, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_17 :
    pcp048_odBoxOk 2
      ⟨2989, 3021, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_18 :
    pcp048_odBoxOk 2
      ⟨3021, 3053, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_19 :
    pcp048_odBoxOk 2
      ⟨3053, 3085, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_20 :
    pcp048_odBoxOk 2
      ⟨3085, 3117, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_21 :
    pcp048_odBoxOk 2
      ⟨3117, 3149, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_22 :
    pcp048_odBoxOk 2
      ⟨3149, 3181, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_23 :
    pcp048_odBoxOk 2
      ⟨3181, 3213, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_24 :
    pcp048_odBoxOk 2
      ⟨3213, 3245, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_25 :
    pcp048_odBoxOk 2
      ⟨3245, 3277, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_26 :
    pcp048_odBoxOk 2
      ⟨3277, 3309, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_27 :
    pcp048_odBoxOk 2
      ⟨3309, 3341, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_28 :
    pcp048_odBoxOk 2
      ⟨3341, 3373, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_29 :
    pcp048_odBoxOk 2
      ⟨3373, 3405, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_30 :
    pcp048_odBoxOk 2
      ⟨3405, 3437, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_31 :
    pcp048_odBoxOk 2
      ⟨3437, 3469, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_32 :
    pcp048_odBoxOk 2
      ⟨3469, 3501, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_33 :
    pcp048_odBoxOk 2
      ⟨3501, 3533, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_34 :
    pcp048_odBoxOk 2
      ⟨3533, 3565, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_35 :
    pcp048_odBoxOk 2
      ⟨3565, 3597, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_36 :
    pcp048_odBoxOk 2
      ⟨3597, 3629, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_37 :
    pcp048_odBoxOk 2
      ⟨3629, 3661, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_38 :
    pcp048_odBoxOk 2
      ⟨3661, 3693, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_39 :
    pcp048_odBoxOk 2
      ⟨3693, 3725, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_40 :
    pcp048_odBoxOk 2
      ⟨3725, 3757, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_41 :
    pcp048_odBoxOk 2
      ⟨3757, 3789, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_42 :
    pcp048_odBoxOk 2
      ⟨3789, 3821, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_43 :
    pcp048_odBoxOk 2
      ⟨3821, 3853, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_44 :
    pcp048_odBoxOk 2
      ⟨3853, 3885, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_45 :
    pcp048_odBoxOk 2
      ⟨3885, 3917, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_46 :
    pcp048_odBoxOk 2
      ⟨3917, 3949, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_47 :
    pcp048_odBoxOk 2
      ⟨3949, 3981, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_48 :
    pcp048_odBoxOk 2
      ⟨3981, 4013, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_49 :
    pcp048_odBoxOk 2
      ⟨4013, 4045, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_50 :
    pcp048_odBoxOk 2
      ⟨4045, 4077, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_51 :
    pcp048_odBoxOk 2
      ⟨4077, 4109, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_52 :
    pcp048_odBoxOk 2
      ⟨4109, 4141, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_53 :
    pcp048_odBoxOk 2
      ⟨4141, 4173, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_54 :
    pcp048_odBoxOk 2
      ⟨4173, 4205, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_55 :
    pcp048_odBoxOk 2
      ⟨4205, 4237, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_56 :
    pcp048_odBoxOk 2
      ⟨4237, 4269, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_57 :
    pcp048_odBoxOk 2
      ⟨4269, 4301, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_58 :
    pcp048_odBoxOk 2
      ⟨4301, 4333, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_59 :
    pcp048_odBoxOk 2
      ⟨4333, 4365, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_60 :
    pcp048_odBoxOk 2
      ⟨4365, 4397, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_61 :
    pcp048_odBoxOk 2
      ⟨4397, 4429, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_62 :
    pcp048_odBoxOk 2
      ⟨4429, 4461, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_63 :
    pcp048_odBoxOk 2
      ⟨4461, 4493, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_64 :
    pcp048_odBoxOk 2
      ⟨4493, 4525, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_65 :
    pcp048_odBoxOk 2
      ⟨4525, 4557, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_66 :
    pcp048_odBoxOk 2
      ⟨4557, 4589, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_67 :
    pcp048_odBoxOk 2
      ⟨4589, 4653, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_68 :
    pcp048_odBoxOk 2
      ⟨4653, 4717, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_69 :
    pcp048_odBoxOk 2
      ⟨4717, 4781, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_70 :
    pcp048_odBoxOk 2
      ⟨4781, 4845, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_71 :
    pcp048_odBoxOk 2
      ⟨4845, 4909, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_72 :
    pcp048_odBoxOk 2
      ⟨4909, 4973, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_73 :
    pcp048_odBoxOk 2
      ⟨4973, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_74 :
    pcp048_odBoxOk 2
      ⟨5037, 5101, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_75 :
    pcp048_odBoxOk 2
      ⟨5101, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_76 :
    pcp048_odBoxOk 2
      ⟨5165, 5229, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_77 :
    pcp048_odBoxOk 2
      ⟨5229, 5293, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_78 :
    pcp048_odBoxOk 2
      ⟨5293, 5357, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_79 :
    pcp048_odBoxOk 2
      ⟨5357, 5421, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_80 :
    pcp048_odBoxOk 2
      ⟨5421, 5485, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_81 :
    pcp048_odBoxOk 2
      ⟨5485, 5549, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_82 :
    pcp048_odBoxOk 2
      ⟨5549, 5613, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_83 :
    pcp048_odBoxOk 2
      ⟨5613, 5677, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_84 :
    pcp048_odBoxOk 2
      ⟨5677, 5741, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_85 :
    pcp048_odBoxOk 2
      ⟨5741, 5805, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_86 :
    pcp048_odBoxOk 2
      ⟨5805, 5869, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_87 :
    pcp048_odBoxOk 2
      ⟨5869, 5933, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_88 :
    pcp048_odBoxOk 2
      ⟨5933, 6061, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_89 :
    pcp048_odBoxOk 2
      ⟨6061, 6189, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_90 :
    pcp048_odBoxOk 2
      ⟨6189, 6317, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_91 :
    pcp048_odBoxOk 2
      ⟨6317, 6445, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_92 :
    pcp048_odBoxOk 2
      ⟨6445, 6573, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_93 :
    pcp048_odBoxOk 2
      ⟨6573, 6701, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_94 :
    pcp048_odBoxOk 2
      ⟨6701, 6829, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_95 :
    pcp048_odBoxOk 2
      ⟨6829, 6957, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_96 :
    pcp048_odBoxOk 2
      ⟨6957, 7085, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_97 :
    pcp048_odBoxOk 2
      ⟨7085, 7213, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_98 :
    pcp048_odBoxOk 2
      ⟨7213, 7341, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_99 :
    pcp048_odBoxOk 2
      ⟨7341, 7469, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_100 :
    pcp048_odBoxOk 2
      ⟨7469, 7597, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_101 :
    pcp048_odBoxOk 2
      ⟨7597, 7725, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_102 :
    pcp048_odBoxOk 2
      ⟨7725, 7853, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_103 :
    pcp048_odBoxOk 2
      ⟨7853, 7981, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_104 :
    pcp048_odBoxOk 2
      ⟨7981, 8109, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_105 :
    pcp048_odBoxOk 2
      ⟨8109, 8365, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_106 :
    pcp048_odBoxOk 2
      ⟨8365, 8621, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_107 :
    pcp048_odBoxOk 2
      ⟨8621, 8877, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_108 :
    pcp048_odBoxOk 2
      ⟨8877, 9133, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_109 :
    pcp048_odBoxOk 2
      ⟨9133, 9389, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_110 :
    pcp048_odBoxOk 2
      ⟨9389, 9645, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_111 :
    pcp048_odBoxOk 2
      ⟨9645, 9901, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_112 :
    pcp048_odBoxOk 2
      ⟨9901, 10157, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_113 :
    pcp048_odBoxOk 2
      ⟨10157, 10413, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_114 :
    pcp048_odBoxOk 2
      ⟨10413, 10669, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_115 :
    pcp048_odBoxOk 2
      ⟨10669, 10925, 512, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_116 :
    pcp048_odBoxOk 2
      ⟨10925, 11181, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_117 :
    pcp048_odBoxOk 2
      ⟨11181, 11437, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_118 :
    pcp048_odBoxOk 2
      ⟨11437, 11693, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_119 :
    pcp048_odBoxOk 2
      ⟨11693, 11949, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_120 :
    pcp048_odBoxOk 2
      ⟨11949, 12461, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_121 :
    pcp048_odBoxOk 2
      ⟨12461, 12973, 512, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_122 :
    pcp048_odBoxOk 2
      ⟨12973, 13485, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_123 :
    pcp048_odBoxOk 2
      ⟨13485, 13997, 512, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_124 :
    pcp048_odBoxOk 2
      ⟨13997, 14509, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_125 :
    pcp048_odBoxOk 2
      ⟨14509, 15021, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_126 :
    pcp048_odBoxOk 2
      ⟨15021, 15533, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_127 :
    pcp048_odBoxOk 2
      ⟨15533, 16045, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_128 :
    pcp048_odBoxOk 2
      ⟨16045, 16557, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_129 :
    pcp048_odBoxOk 2
      ⟨16557, 17069, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_130 :
    pcp048_odBoxOk 2
      ⟨17069, 17581, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_131 :
    pcp048_odBoxOk 2
      ⟨17581, 18093, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_132 :
    pcp048_odBoxOk 2
      ⟨18093, 18605, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_133 :
    pcp048_odBoxOk 2
      ⟨18605, 19117, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_134 :
    pcp048_odBoxOk 2
      ⟨19117, 19629, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_135 :
    pcp048_odBoxOk 2
      ⟨19629, 20653, 512, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_136 :
    pcp048_odBoxOk 2
      ⟨20653, 21677, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_137 :
    pcp048_odBoxOk 2
      ⟨21677, 22701, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_138 :
    pcp048_odBoxOk 2
      ⟨45402, 47277, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od2_s1_139 :
    pcp048_odBoxOk 2
      ⟨47277, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp048_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2743, 2745, 512, 49, 13, 1, false⟩, ⟨2745, 2749, 512, 43, 13, 1, false⟩,
   ⟨2749, 2757, 512, 43, 13, 1, false⟩, ⟨2757, 2765, 512, 43, 12, 1, false⟩,
   ⟨2765, 2781, 512, 43, 14, 2, false⟩, ⟨2781, 2797, 512, 43, 13, 1, false⟩,
   ⟨2797, 2813, 512, 43, 11, 1, false⟩, ⟨2813, 2829, 512, 43, 11, 1, false⟩,
   ⟨2829, 2845, 512, 43, 11, 1, false⟩, ⟨2845, 2861, 512, 43, 11, 1, false⟩,
   ⟨2861, 2877, 512, 43, 11, 1, false⟩, ⟨2877, 2893, 512, 43, 11, 1, false⟩,
   ⟨2893, 2909, 512, 43, 10, 1, false⟩, ⟨2909, 2925, 512, 43, 10, 1, false⟩,
   ⟨2925, 2941, 512, 43, 10, 1, false⟩, ⟨2941, 2957, 512, 43, 10, 1, false⟩,
   ⟨2957, 2989, 512, 43, 13, 2, false⟩, ⟨2989, 3021, 512, 43, 12, 1, false⟩,
   ⟨3021, 3053, 512, 43, 11, 1, false⟩, ⟨3053, 3085, 512, 43, 11, 1, false⟩,
   ⟨3085, 3117, 512, 42, 11, 1, false⟩, ⟨3117, 3149, 512, 42, 10, 1, false⟩,
   ⟨3149, 3181, 512, 42, 10, 1, false⟩, ⟨3181, 3213, 512, 42, 10, 1, false⟩,
   ⟨3213, 3245, 512, 42, 9, 1, false⟩, ⟨3245, 3277, 512, 42, 9, 1, false⟩,
   ⟨3277, 3309, 512, 42, 9, 1, false⟩, ⟨3309, 3341, 512, 42, 9, 1, false⟩,
   ⟨3341, 3373, 512, 42, 9, 1, false⟩, ⟨3373, 3405, 512, 42, 9, 1, false⟩,
   ⟨3405, 3437, 512, 42, 9, 1, false⟩, ⟨3437, 3469, 512, 42, 9, 1, false⟩,
   ⟨3469, 3501, 512, 42, 9, 1, false⟩, ⟨3501, 3533, 512, 42, 9, 1, false⟩,
   ⟨3533, 3565, 512, 42, 9, 1, false⟩, ⟨3565, 3597, 512, 42, 9, 1, false⟩,
   ⟨3597, 3629, 512, 41, 9, 1, false⟩, ⟨3629, 3661, 512, 41, 9, 1, false⟩,
   ⟨3661, 3693, 512, 41, 9, 1, false⟩, ⟨3693, 3725, 512, 41, 9, 1, false⟩,
   ⟨3725, 3757, 512, 41, 9, 1, false⟩, ⟨3757, 3789, 512, 41, 9, 1, false⟩,
   ⟨3789, 3821, 512, 41, 9, 1, false⟩, ⟨3821, 3853, 512, 41, 9, 1, false⟩,
   ⟨3853, 3885, 512, 41, 9, 1, false⟩, ⟨3885, 3917, 512, 41, 8, 1, false⟩,
   ⟨3917, 3949, 512, 41, 8, 1, false⟩, ⟨3949, 3981, 512, 41, 8, 1, false⟩,
   ⟨3981, 4013, 512, 41, 8, 1, false⟩, ⟨4013, 4045, 512, 41, 8, 1, false⟩,
   ⟨4045, 4077, 512, 41, 8, 1, false⟩, ⟨4077, 4109, 512, 41, 8, 1, false⟩,
   ⟨4109, 4141, 512, 40, 7, 1, false⟩, ⟨4141, 4173, 512, 40, 7, 1, false⟩,
   ⟨4173, 4205, 512, 40, 7, 1, false⟩, ⟨4205, 4237, 512, 40, 7, 1, false⟩,
   ⟨4237, 4269, 512, 40, 7, 1, false⟩, ⟨4269, 4301, 512, 40, 7, 1, false⟩,
   ⟨4301, 4333, 512, 40, 7, 1, false⟩, ⟨4333, 4365, 512, 40, 7, 1, false⟩]
def pcp048_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4365, 4397, 512, 40, 7, 1, false⟩, ⟨4397, 4429, 512, 40, 7, 1, false⟩,
   ⟨4429, 4461, 512, 40, 7, 1, false⟩, ⟨4461, 4493, 512, 40, 7, 1, false⟩,
   ⟨4493, 4525, 512, 40, 7, 1, false⟩, ⟨4525, 4557, 512, 40, 7, 1, false⟩,
   ⟨4557, 4589, 512, 40, 7, 1, false⟩, ⟨4589, 4653, 512, 40, 11, 1, false⟩,
   ⟨4653, 4717, 512, 39, 9, 1, false⟩, ⟨4717, 4781, 512, 39, 9, 1, false⟩,
   ⟨4781, 4845, 512, 39, 8, 1, false⟩, ⟨4845, 4909, 512, 39, 7, 1, false⟩,
   ⟨4909, 4973, 512, 39, 7, 1, false⟩, ⟨4973, 5037, 512, 39, 7, 1, false⟩,
   ⟨5037, 5101, 512, 39, 7, 1, false⟩, ⟨5101, 5165, 512, 39, 7, 1, false⟩,
   ⟨5165, 5229, 512, 38, 7, 1, false⟩, ⟨5229, 5293, 512, 38, 7, 1, false⟩,
   ⟨5293, 5357, 512, 38, 7, 1, false⟩, ⟨5357, 5421, 512, 38, 7, 1, false⟩,
   ⟨5421, 5485, 512, 38, 7, 1, false⟩, ⟨5485, 5549, 512, 38, 6, 1, false⟩,
   ⟨5549, 5613, 512, 38, 6, 1, false⟩, ⟨5613, 5677, 512, 38, 5, 1, false⟩,
   ⟨5677, 5741, 512, 37, 5, 1, false⟩, ⟨5741, 5805, 512, 37, 5, 1, false⟩,
   ⟨5805, 5869, 512, 37, 5, 1, false⟩, ⟨5869, 5933, 512, 37, 5, 1, false⟩,
   ⟨5933, 6061, 512, 37, 9, 1, false⟩, ⟨6061, 6189, 512, 37, 7, 1, false⟩,
   ⟨6189, 6317, 512, 36, 7, 1, false⟩, ⟨6317, 6445, 512, 36, 7, 1, false⟩,
   ⟨6445, 6573, 512, 36, 6, 1, false⟩, ⟨6573, 6701, 512, 36, 5, 1, false⟩,
   ⟨6701, 6829, 512, 35, 5, 1, false⟩, ⟨6829, 6957, 512, 35, 5, 1, false⟩,
   ⟨6957, 7085, 512, 35, 5, 1, false⟩, ⟨7085, 7213, 512, 35, 5, 1, false⟩,
   ⟨7213, 7341, 512, 34, 5, 1, false⟩, ⟨7341, 7469, 512, 34, 5, 1, false⟩,
   ⟨7469, 7597, 512, 34, 5, 1, false⟩, ⟨7597, 7725, 512, 34, 5, 1, false⟩,
   ⟨7725, 7853, 512, 33, 5, 1, false⟩, ⟨7853, 7981, 512, 33, 5, 1, false⟩,
   ⟨7981, 8109, 512, 33, 5, 1, false⟩, ⟨8109, 8365, 512, 33, 7, 1, false⟩,
   ⟨8365, 8621, 512, 32, 6, 1, false⟩, ⟨8621, 8877, 512, 32, 5, 1, false⟩,
   ⟨8877, 9133, 512, 31, 5, 1, false⟩, ⟨9133, 9389, 512, 31, 5, 1, false⟩,
   ⟨9389, 9645, 512, 30, 5, 1, false⟩, ⟨9645, 9901, 512, 30, 5, 1, false⟩,
   ⟨9901, 10157, 512, 29, 5, 1, false⟩, ⟨10157, 10413, 512, 29, 5, 1, false⟩,
   ⟨10413, 10669, 512, 28, 5, 1, false⟩, ⟨10669, 10925, 512, 28, 4, 1, false⟩,
   ⟨10925, 11181, 512, 27, 4, 1, false⟩, ⟨11181, 11437, 512, 27, 4, 1, false⟩,
   ⟨11437, 11693, 512, 26, 5, 0, false⟩, ⟨11693, 11949, 512, 26, 5, 0, false⟩]
def pcp048_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨11949, 12461, 512, 25, 7, 1, false⟩, ⟨12461, 12973, 512, 24, 5, 1, false⟩,
   ⟨12973, 13485, 512, 23, 5, 1, false⟩, ⟨13485, 13997, 512, 22, 7, 0, false⟩,
   ⟨13997, 14509, 512, 21, 5, 0, false⟩, ⟨14509, 15021, 512, 20, 5, 0, false⟩,
   ⟨15021, 15533, 512, 19, 5, 0, false⟩, ⟨15533, 16045, 512, 18, 5, 0, false⟩,
   ⟨16045, 16557, 512, 17, 5, 0, false⟩, ⟨16557, 17069, 512, 16, 4, 0, false⟩,
   ⟨17069, 17581, 512, 15, 4, 0, false⟩, ⟨17581, 18093, 512, 14, 4, 0, false⟩,
   ⟨18093, 18605, 512, 13, 4, 0, false⟩, ⟨18605, 19117, 512, 12, 4, 0, false⟩,
   ⟨19117, 19629, 512, 11, 4, 0, false⟩, ⟨19629, 20653, 512, 10, 6, 1, false⟩,
   ⟨20653, 21677, 512, 8, 5, 0, false⟩, ⟨21677, 22701, 512, 6, 5, 0, false⟩,
   ⟨45402, 47277, 1024, 4, 3, 0, false⟩, ⟨47277, 49152, 1024, 2, 2, 0, false⟩]
def pcp048_od2_s1_boxes : List OddFastBox :=
  pcp048_od2_s1_boxes_c0 ++ pcp048_od2_s1_boxes_c1 ++ pcp048_od2_s1_boxes_c2
private theorem pcp048_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      4365 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      2743 512 (pcp048_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_59 <|
  hr
private theorem pcp048_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      11949 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      4365 512 (pcp048_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_119 <|
  hr
private theorem pcp048_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      11949 512 pcp048_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od2_s1_139 <|
  checkOddSegFast_nil (by decide)
theorem pcp048_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 2 48 1 49152 1024
      2743 512 pcp048_od2_s1_boxes = true :=
  pcp048_od2_s1_ok_s0 <|
  pcp048_od2_s1_ok_s1 <|
  pcp048_od2_s1_ok_last

theorem pcp048_od2_s1 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 2
        2743 512 49152 1024) :=
  pcp048_oddSeg 2 2743 512 (by decide) 49152 1024 (by decide)
    pcp048_od2_s1_boxes rfl pcp048_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
