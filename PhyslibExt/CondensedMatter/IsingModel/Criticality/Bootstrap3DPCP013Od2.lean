/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od2_s0_0 :
    pcp013_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_1 :
    pcp013_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_2 :
    pcp013_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_3 :
    pcp013_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_4 :
    pcp013_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_5 :
    pcp013_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_6 :
    pcp013_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_7 :
    pcp013_odBoxOk 2
      ⟨436, 437, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od2_s0_8 :
    pcp013_odBoxOk 2
      ⟨1748, 1749, 512, 51, 17, 5, true⟩ = true := by
  decide +kernel
def pcp013_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨106, 107, 32, 45, 11, 1, true⟩,
   ⟨107, 108, 32, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 15, 4, true⟩,
   ⟨436, 437, 128, 45, 15, 4, true⟩, ⟨1748, 1749, 512, 51, 17, 5, true⟩]
theorem pcp013_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 1749 512 24 8 pcp013_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od2_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 2
        24 8 1749 512) :=
  pcp013_oddSeg 2 24 8 (by decide) 1749 512 (by decide)
    pcp013_od2_s0_boxes rfl pcp013_od2_s0_ok

theorem pcp013_od2_s1_0 :
    pcp013_odBoxOk 2
      ⟨2597, 2599, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_1 :
    pcp013_odBoxOk 2
      ⟨2599, 2603, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_2 :
    pcp013_odBoxOk 2
      ⟨2603, 2611, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_3 :
    pcp013_odBoxOk 2
      ⟨2611, 2619, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_4 :
    pcp013_odBoxOk 2
      ⟨2619, 2627, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_5 :
    pcp013_odBoxOk 2
      ⟨2627, 2635, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_6 :
    pcp013_odBoxOk 2
      ⟨2635, 2643, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_7 :
    pcp013_odBoxOk 2
      ⟨2643, 2659, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_8 :
    pcp013_odBoxOk 2
      ⟨2659, 2675, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_9 :
    pcp013_odBoxOk 2
      ⟨2675, 2691, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_10 :
    pcp013_odBoxOk 2
      ⟨2691, 2707, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_11 :
    pcp013_odBoxOk 2
      ⟨2707, 2723, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_12 :
    pcp013_odBoxOk 2
      ⟨2723, 2739, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_13 :
    pcp013_odBoxOk 2
      ⟨2739, 2755, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_14 :
    pcp013_odBoxOk 2
      ⟨2755, 2771, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_15 :
    pcp013_odBoxOk 2
      ⟨2771, 2787, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_16 :
    pcp013_odBoxOk 2
      ⟨2787, 2803, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_17 :
    pcp013_odBoxOk 2
      ⟨2803, 2819, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_18 :
    pcp013_odBoxOk 2
      ⟨2819, 2835, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_19 :
    pcp013_odBoxOk 2
      ⟨2835, 2851, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_20 :
    pcp013_odBoxOk 2
      ⟨2851, 2867, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_21 :
    pcp013_odBoxOk 2
      ⟨2867, 2883, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_22 :
    pcp013_odBoxOk 2
      ⟨2883, 2899, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_23 :
    pcp013_odBoxOk 2
      ⟨2899, 2915, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_24 :
    pcp013_odBoxOk 2
      ⟨2915, 2931, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_25 :
    pcp013_odBoxOk 2
      ⟨2931, 2947, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_26 :
    pcp013_odBoxOk 2
      ⟨2947, 2963, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_27 :
    pcp013_odBoxOk 2
      ⟨2963, 2979, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_28 :
    pcp013_odBoxOk 2
      ⟨2979, 3011, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_29 :
    pcp013_odBoxOk 2
      ⟨3011, 3043, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_30 :
    pcp013_odBoxOk 2
      ⟨3043, 3075, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_31 :
    pcp013_odBoxOk 2
      ⟨3075, 3107, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_32 :
    pcp013_odBoxOk 2
      ⟨3107, 3139, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_33 :
    pcp013_odBoxOk 2
      ⟨3139, 3171, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_34 :
    pcp013_odBoxOk 2
      ⟨3171, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_35 :
    pcp013_odBoxOk 2
      ⟨3203, 3235, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_36 :
    pcp013_odBoxOk 2
      ⟨3235, 3267, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_37 :
    pcp013_odBoxOk 2
      ⟨3267, 3299, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_38 :
    pcp013_odBoxOk 2
      ⟨3299, 3331, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_39 :
    pcp013_odBoxOk 2
      ⟨3331, 3363, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_40 :
    pcp013_odBoxOk 2
      ⟨3363, 3395, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_41 :
    pcp013_odBoxOk 2
      ⟨3395, 3427, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_42 :
    pcp013_odBoxOk 2
      ⟨3427, 3459, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_43 :
    pcp013_odBoxOk 2
      ⟨3459, 3491, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_44 :
    pcp013_odBoxOk 2
      ⟨3491, 3523, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_45 :
    pcp013_odBoxOk 2
      ⟨3523, 3555, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_46 :
    pcp013_odBoxOk 2
      ⟨3555, 3587, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_47 :
    pcp013_odBoxOk 2
      ⟨3587, 3619, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_48 :
    pcp013_odBoxOk 2
      ⟨3619, 3651, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_49 :
    pcp013_odBoxOk 2
      ⟨3651, 3683, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_50 :
    pcp013_odBoxOk 2
      ⟨3683, 3715, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_51 :
    pcp013_odBoxOk 2
      ⟨3715, 3747, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_52 :
    pcp013_odBoxOk 2
      ⟨3747, 3779, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_53 :
    pcp013_odBoxOk 2
      ⟨3779, 3811, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_54 :
    pcp013_odBoxOk 2
      ⟨3811, 3843, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_55 :
    pcp013_odBoxOk 2
      ⟨3843, 3875, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_56 :
    pcp013_odBoxOk 2
      ⟨3875, 3907, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_57 :
    pcp013_odBoxOk 2
      ⟨3907, 3939, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_58 :
    pcp013_odBoxOk 2
      ⟨3939, 3971, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_59 :
    pcp013_odBoxOk 2
      ⟨3971, 4003, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_60 :
    pcp013_odBoxOk 2
      ⟨4003, 4035, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_61 :
    pcp013_odBoxOk 2
      ⟨4035, 4067, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_62 :
    pcp013_odBoxOk 2
      ⟨4067, 4099, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_63 :
    pcp013_odBoxOk 2
      ⟨4099, 4131, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_64 :
    pcp013_odBoxOk 2
      ⟨4131, 4163, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_65 :
    pcp013_odBoxOk 2
      ⟨4163, 4195, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_66 :
    pcp013_odBoxOk 2
      ⟨4195, 4259, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_67 :
    pcp013_odBoxOk 2
      ⟨4259, 4323, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_68 :
    pcp013_odBoxOk 2
      ⟨4323, 4387, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_69 :
    pcp013_odBoxOk 2
      ⟨4387, 4451, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_70 :
    pcp013_odBoxOk 2
      ⟨4451, 4515, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_71 :
    pcp013_odBoxOk 2
      ⟨4515, 4579, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_72 :
    pcp013_odBoxOk 2
      ⟨4579, 4643, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_73 :
    pcp013_odBoxOk 2
      ⟨4643, 4707, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_74 :
    pcp013_odBoxOk 2
      ⟨4707, 4771, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_75 :
    pcp013_odBoxOk 2
      ⟨4771, 4835, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_76 :
    pcp013_odBoxOk 2
      ⟨4835, 4899, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_77 :
    pcp013_odBoxOk 2
      ⟨4899, 4963, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_78 :
    pcp013_odBoxOk 2
      ⟨4963, 5027, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_79 :
    pcp013_odBoxOk 2
      ⟨5027, 5091, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_80 :
    pcp013_odBoxOk 2
      ⟨5091, 5155, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_81 :
    pcp013_odBoxOk 2
      ⟨5155, 5219, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_82 :
    pcp013_odBoxOk 2
      ⟨5219, 5283, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_83 :
    pcp013_odBoxOk 2
      ⟨5283, 5347, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_84 :
    pcp013_odBoxOk 2
      ⟨5347, 5411, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_85 :
    pcp013_odBoxOk 2
      ⟨5411, 5475, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_86 :
    pcp013_odBoxOk 2
      ⟨5475, 5603, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_87 :
    pcp013_odBoxOk 2
      ⟨5603, 5731, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_88 :
    pcp013_odBoxOk 2
      ⟨5731, 5859, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_89 :
    pcp013_odBoxOk 2
      ⟨5859, 5987, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_90 :
    pcp013_odBoxOk 2
      ⟨5987, 6115, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_91 :
    pcp013_odBoxOk 2
      ⟨6115, 6243, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_92 :
    pcp013_odBoxOk 2
      ⟨6243, 6371, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_93 :
    pcp013_odBoxOk 2
      ⟨6371, 6499, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_94 :
    pcp013_odBoxOk 2
      ⟨6499, 6627, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_95 :
    pcp013_odBoxOk 2
      ⟨6627, 6755, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_96 :
    pcp013_odBoxOk 2
      ⟨6755, 6883, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_97 :
    pcp013_odBoxOk 2
      ⟨6883, 7011, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_98 :
    pcp013_odBoxOk 2
      ⟨7011, 7139, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_99 :
    pcp013_odBoxOk 2
      ⟨7139, 7267, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_100 :
    pcp013_odBoxOk 2
      ⟨7267, 7395, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_101 :
    pcp013_odBoxOk 2
      ⟨7395, 7523, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_102 :
    pcp013_odBoxOk 2
      ⟨7523, 7651, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_103 :
    pcp013_odBoxOk 2
      ⟨7651, 7779, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_104 :
    pcp013_odBoxOk 2
      ⟨7779, 7907, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_105 :
    pcp013_odBoxOk 2
      ⟨7907, 8163, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_106 :
    pcp013_odBoxOk 2
      ⟨8163, 8419, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_107 :
    pcp013_odBoxOk 2
      ⟨8419, 8675, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_108 :
    pcp013_odBoxOk 2
      ⟨8675, 8931, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_109 :
    pcp013_odBoxOk 2
      ⟨8931, 9187, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_110 :
    pcp013_odBoxOk 2
      ⟨9187, 9443, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_111 :
    pcp013_odBoxOk 2
      ⟨9443, 9699, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_112 :
    pcp013_odBoxOk 2
      ⟨9699, 9955, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_113 :
    pcp013_odBoxOk 2
      ⟨9955, 10211, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_114 :
    pcp013_odBoxOk 2
      ⟨10211, 10467, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_115 :
    pcp013_odBoxOk 2
      ⟨10467, 10723, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_116 :
    pcp013_odBoxOk 2
      ⟨10723, 10979, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_117 :
    pcp013_odBoxOk 2
      ⟨10979, 11235, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_118 :
    pcp013_odBoxOk 2
      ⟨11235, 11491, 512, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_119 :
    pcp013_odBoxOk 2
      ⟨11491, 11747, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_120 :
    pcp013_odBoxOk 2
      ⟨11747, 12003, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_121 :
    pcp013_odBoxOk 2
      ⟨12003, 12259, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_122 :
    pcp013_odBoxOk 2
      ⟨12259, 12771, 512, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_123 :
    pcp013_odBoxOk 2
      ⟨12771, 13283, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_124 :
    pcp013_odBoxOk 2
      ⟨13283, 13795, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_125 :
    pcp013_odBoxOk 2
      ⟨13795, 14307, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_126 :
    pcp013_odBoxOk 2
      ⟨14307, 14819, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_127 :
    pcp013_odBoxOk 2
      ⟨14819, 15331, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_128 :
    pcp013_odBoxOk 2
      ⟨15331, 15843, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_129 :
    pcp013_odBoxOk 2
      ⟨15843, 16355, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_130 :
    pcp013_odBoxOk 2
      ⟨16355, 16867, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_131 :
    pcp013_odBoxOk 2
      ⟨16867, 17379, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_132 :
    pcp013_odBoxOk 2
      ⟨17379, 17891, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_133 :
    pcp013_odBoxOk 2
      ⟨17891, 18403, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_134 :
    pcp013_odBoxOk 2
      ⟨18403, 18915, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_135 :
    pcp013_odBoxOk 2
      ⟨18915, 19427, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_136 :
    pcp013_odBoxOk 2
      ⟨19427, 19939, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_137 :
    pcp013_odBoxOk 2
      ⟨19939, 20451, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_138 :
    pcp013_odBoxOk 2
      ⟨20451, 20963, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_139 :
    pcp013_odBoxOk 2
      ⟨20963, 21987, 512, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_140 :
    pcp013_odBoxOk 2
      ⟨21987, 23011, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_141 :
    pcp013_odBoxOk 2
      ⟨46022, 47587, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od2_s1_142 :
    pcp013_odBoxOk 2
      ⟨47587, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp013_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2597, 2599, 512, 49, 14, 1, false⟩, ⟨2599, 2603, 512, 43, 14, 1, false⟩,
   ⟨2603, 2611, 512, 43, 15, 1, false⟩, ⟨2611, 2619, 512, 43, 13, 1, false⟩,
   ⟨2619, 2627, 512, 43, 13, 1, false⟩, ⟨2627, 2635, 512, 43, 12, 1, false⟩,
   ⟨2635, 2643, 512, 43, 12, 1, false⟩, ⟨2643, 2659, 512, 43, 14, 1, false⟩,
   ⟨2659, 2675, 512, 43, 13, 1, false⟩, ⟨2675, 2691, 512, 43, 12, 1, false⟩,
   ⟨2691, 2707, 512, 43, 11, 1, false⟩, ⟨2707, 2723, 512, 43, 11, 1, false⟩,
   ⟨2723, 2739, 512, 43, 11, 1, false⟩, ⟨2739, 2755, 512, 43, 11, 1, false⟩,
   ⟨2755, 2771, 512, 43, 11, 1, false⟩, ⟨2771, 2787, 512, 43, 11, 1, false⟩,
   ⟨2787, 2803, 512, 43, 11, 1, false⟩, ⟨2803, 2819, 512, 43, 10, 1, false⟩,
   ⟨2819, 2835, 512, 43, 10, 1, false⟩, ⟨2835, 2851, 512, 43, 10, 1, false⟩,
   ⟨2851, 2867, 512, 43, 10, 1, false⟩, ⟨2867, 2883, 512, 43, 10, 1, false⟩,
   ⟨2883, 2899, 512, 43, 10, 1, false⟩, ⟨2899, 2915, 512, 43, 9, 1, false⟩,
   ⟨2915, 2931, 512, 43, 9, 1, false⟩, ⟨2931, 2947, 512, 43, 9, 1, false⟩,
   ⟨2947, 2963, 512, 43, 9, 1, false⟩, ⟨2963, 2979, 512, 43, 9, 1, false⟩,
   ⟨2979, 3011, 512, 43, 13, 1, false⟩, ⟨3011, 3043, 512, 43, 12, 1, false⟩,
   ⟨3043, 3075, 512, 43, 11, 1, false⟩, ⟨3075, 3107, 512, 42, 11, 1, false⟩,
   ⟨3107, 3139, 512, 42, 11, 1, false⟩, ⟨3139, 3171, 512, 42, 11, 1, false⟩,
   ⟨3171, 3203, 512, 42, 11, 1, false⟩, ⟨3203, 3235, 512, 42, 11, 1, false⟩,
   ⟨3235, 3267, 512, 42, 10, 1, false⟩, ⟨3267, 3299, 512, 42, 10, 1, false⟩,
   ⟨3299, 3331, 512, 42, 10, 1, false⟩, ⟨3331, 3363, 512, 42, 10, 1, false⟩,
   ⟨3363, 3395, 512, 42, 9, 1, false⟩, ⟨3395, 3427, 512, 42, 9, 1, false⟩,
   ⟨3427, 3459, 512, 42, 9, 1, false⟩, ⟨3459, 3491, 512, 42, 9, 1, false⟩,
   ⟨3491, 3523, 512, 42, 9, 1, false⟩, ⟨3523, 3555, 512, 42, 9, 1, false⟩,
   ⟨3555, 3587, 512, 42, 9, 1, false⟩, ⟨3587, 3619, 512, 41, 9, 1, false⟩,
   ⟨3619, 3651, 512, 41, 9, 1, false⟩, ⟨3651, 3683, 512, 41, 9, 1, false⟩,
   ⟨3683, 3715, 512, 41, 9, 1, false⟩, ⟨3715, 3747, 512, 41, 9, 1, false⟩,
   ⟨3747, 3779, 512, 41, 9, 1, false⟩, ⟨3779, 3811, 512, 41, 9, 1, false⟩,
   ⟨3811, 3843, 512, 41, 9, 1, false⟩, ⟨3843, 3875, 512, 41, 8, 1, false⟩,
   ⟨3875, 3907, 512, 41, 8, 1, false⟩, ⟨3907, 3939, 512, 41, 8, 1, false⟩,
   ⟨3939, 3971, 512, 41, 7, 1, false⟩, ⟨3971, 4003, 512, 41, 7, 1, false⟩]
def pcp013_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4003, 4035, 512, 41, 7, 1, false⟩, ⟨4035, 4067, 512, 41, 7, 1, false⟩,
   ⟨4067, 4099, 512, 41, 7, 1, false⟩, ⟨4099, 4131, 512, 40, 7, 1, false⟩,
   ⟨4131, 4163, 512, 40, 7, 1, false⟩, ⟨4163, 4195, 512, 40, 7, 1, false⟩,
   ⟨4195, 4259, 512, 40, 11, 1, false⟩, ⟨4259, 4323, 512, 40, 9, 1, false⟩,
   ⟨4323, 4387, 512, 40, 9, 1, false⟩, ⟨4387, 4451, 512, 40, 8, 1, false⟩,
   ⟨4451, 4515, 512, 40, 7, 1, false⟩, ⟨4515, 4579, 512, 40, 7, 1, false⟩,
   ⟨4579, 4643, 512, 40, 7, 1, false⟩, ⟨4643, 4707, 512, 39, 7, 1, false⟩,
   ⟨4707, 4771, 512, 39, 7, 1, false⟩, ⟨4771, 4835, 512, 39, 7, 1, false⟩,
   ⟨4835, 4899, 512, 39, 7, 1, false⟩, ⟨4899, 4963, 512, 39, 7, 1, false⟩,
   ⟨4963, 5027, 512, 39, 7, 1, false⟩, ⟨5027, 5091, 512, 39, 7, 1, false⟩,
   ⟨5091, 5155, 512, 39, 6, 1, false⟩, ⟨5155, 5219, 512, 38, 6, 1, false⟩,
   ⟨5219, 5283, 512, 38, 6, 1, false⟩, ⟨5283, 5347, 512, 38, 5, 1, false⟩,
   ⟨5347, 5411, 512, 38, 5, 1, false⟩, ⟨5411, 5475, 512, 38, 5, 1, false⟩,
   ⟨5475, 5603, 512, 38, 9, 1, false⟩, ⟨5603, 5731, 512, 38, 7, 1, false⟩,
   ⟨5731, 5859, 512, 37, 7, 1, false⟩, ⟨5859, 5987, 512, 37, 7, 1, false⟩,
   ⟨5987, 6115, 512, 37, 6, 1, false⟩, ⟨6115, 6243, 512, 37, 6, 1, false⟩,
   ⟨6243, 6371, 512, 36, 5, 1, false⟩, ⟨6371, 6499, 512, 36, 5, 1, false⟩,
   ⟨6499, 6627, 512, 36, 5, 1, false⟩, ⟨6627, 6755, 512, 36, 5, 1, false⟩,
   ⟨6755, 6883, 512, 35, 5, 1, false⟩, ⟨6883, 7011, 512, 35, 5, 1, false⟩,
   ⟨7011, 7139, 512, 35, 5, 1, false⟩, ⟨7139, 7267, 512, 35, 5, 1, false⟩,
   ⟨7267, 7395, 512, 34, 5, 1, false⟩, ⟨7395, 7523, 512, 34, 5, 1, false⟩,
   ⟨7523, 7651, 512, 34, 5, 1, false⟩, ⟨7651, 7779, 512, 34, 5, 1, false⟩,
   ⟨7779, 7907, 512, 33, 5, 1, false⟩, ⟨7907, 8163, 512, 33, 7, 1, false⟩,
   ⟨8163, 8419, 512, 33, 6, 1, false⟩, ⟨8419, 8675, 512, 32, 5, 1, false⟩,
   ⟨8675, 8931, 512, 32, 5, 1, false⟩, ⟨8931, 9187, 512, 31, 5, 1, false⟩,
   ⟨9187, 9443, 512, 31, 5, 1, false⟩, ⟨9443, 9699, 512, 30, 5, 1, false⟩,
   ⟨9699, 9955, 512, 30, 5, 1, false⟩, ⟨9955, 10211, 512, 29, 5, 1, false⟩,
   ⟨10211, 10467, 512, 29, 5, 1, false⟩, ⟨10467, 10723, 512, 28, 5, 1, false⟩,
   ⟨10723, 10979, 512, 28, 5, 1, false⟩, ⟨10979, 11235, 512, 27, 4, 1, false⟩,
   ⟨11235, 11491, 512, 27, 4, 1, false⟩, ⟨11491, 11747, 512, 26, 4, 1, false⟩]
def pcp013_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨11747, 12003, 512, 26, 6, 0, false⟩, ⟨12003, 12259, 512, 25, 5, 0, false⟩,
   ⟨12259, 12771, 512, 25, 8, 1, false⟩, ⟨12771, 13283, 512, 24, 6, 1, false⟩,
   ⟨13283, 13795, 512, 23, 5, 1, false⟩, ⟨13795, 14307, 512, 22, 5, 1, false⟩,
   ⟨14307, 14819, 512, 21, 6, 0, false⟩, ⟨14819, 15331, 512, 20, 5, 0, false⟩,
   ⟨15331, 15843, 512, 19, 5, 0, false⟩, ⟨15843, 16355, 512, 18, 5, 0, false⟩,
   ⟨16355, 16867, 512, 17, 5, 0, false⟩, ⟨16867, 17379, 512, 16, 5, 0, false⟩,
   ⟨17379, 17891, 512, 15, 5, 0, false⟩, ⟨17891, 18403, 512, 14, 4, 0, false⟩,
   ⟨18403, 18915, 512, 13, 4, 0, false⟩, ⟨18915, 19427, 512, 12, 4, 0, false⟩,
   ⟨19427, 19939, 512, 11, 4, 0, false⟩, ⟨19939, 20451, 512, 10, 4, 0, false⟩,
   ⟨20451, 20963, 512, 9, 4, 0, false⟩, ⟨20963, 21987, 512, 8, 6, 1, false⟩,
   ⟨21987, 23011, 512, 6, 5, 0, false⟩, ⟨46022, 47587, 1024, 4, 3, 0, false⟩,
   ⟨47587, 49152, 1024, 2, 2, 0, false⟩]
def pcp013_od2_s1_boxes : List OddFastBox :=
  pcp013_od2_s1_boxes_c0 ++ pcp013_od2_s1_boxes_c1 ++ pcp013_od2_s1_boxes_c2
private theorem pcp013_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      4003 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      2597 512 (pcp013_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_59 <|
  hr
private theorem pcp013_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      11747 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      4003 512 (pcp013_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_119 <|
  hr
private theorem pcp013_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      11747 512 pcp013_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od2_s1_142 <|
  checkOddSegFast_nil (by decide)
theorem pcp013_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 2 48 1 49152 1024
      2597 512 pcp013_od2_s1_boxes = true :=
  pcp013_od2_s1_ok_s0 <|
  pcp013_od2_s1_ok_s1 <|
  pcp013_od2_s1_ok_last

theorem pcp013_od2_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 2
        2597 512 49152 1024) :=
  pcp013_oddSeg 2 2597 512 (by decide) 49152 1024 (by decide)
    pcp013_od2_s1_boxes rfl pcp013_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
